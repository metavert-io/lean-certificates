import GraphCert.ColorCnf
import GraphCert.IndepCnf

/-!
# Example: the Grötzsch graph is triangle-free with chromatic number 4

`grotzsch = ofEdges 11 E` is the Mycielskian of the 5-cycle: the cycle `0 … 4`, a copy `5 + i` of each cycle
vertex joined to the two cycle neighbours of `i`, and a hub `10` joined to every copy. Proved here:

* `chromaticNumber_eq`: χ = 4. A 4-colouring table, and an LRAT refutation of `colorCNF 11 3 E [0, 1]`
  (3-colourings with the edge `0 — 1` precoloured; the symmetry breaking is proved in `exists_coloring_pre`);
* `cliqueNum_eq`, `cliqueFree_three`: no triangle (an LRAT refutation of "3 pairwise adjacent vertices").

So the Grötzsch graph is a triangle-free graph that needs 4 colours.
-/

namespace GraphCert.Examples.Grotzsch

open GraphCert SatEncodings

def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 6), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 5), (0, 9), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

/-- The Grötzsch graph. -/
abbrev grotzsch : SimpleGraph (Fin 11) := ofEdges 11 E

/-! ## Chromatic number 4 -/

def col4 : List ℕ := [0, 1, 0, 3, 1, 0, 1, 0, 3, 1, 2]

/-- Proof steps of `chiSteps` (24 steps, 90 hints; CNF 73 clauses), packed 7 bits x 285 per chunk. -/
def chiStepsD : List Nat := [0x39b82f8400a6f02260495d043c089ab701b60212cdb06500b1b409a812d68117021655806700acae08c816b5811f02227d406c00869d4c1a4030a9026605fd204b40b9a40908117428837c042b22c24227240d7a6141e3437b2a6cc964e08112c5385065ca045ca85088f120ca9b32793860514904bc09f9209181212411102da4027204dc8049c0989008d81]
noncomputable def chiSteps : List Nat := KernelLrat.unpackC 7 285 161 chiStepsD

theorem col4_ok : colOK 11 4 E col4 = true := by decide +kernel

theorem edge01_ok : cliqueOK 11 E [0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chi_cert : SatGlue.checkL (colorCNF 11 3 E [0, 1]) chiSteps = true := by decide +kernel

/-- No proper 3-colouring. -/
theorem not_colorable_three : ¬ grotzsch.Colorable 3 :=
  not_colorable_of_unsat (SatGlue.checkL_sound _ _ chi_cert) edge01_ok (by decide)

/-- The Grötzsch graph has chromatic number 4. -/
theorem chromaticNumber_eq : grotzsch.chromaticNumber = 4 :=
  chromaticNumber_eq_of_checkL col4_ok chi_cert edge01_ok (by decide)

/-! ## Triangle-free -/

/-- Proof steps of `omegaSteps` (39 steps, 278 hints; CNF 197 clauses), packed 8 bits x 250 per chunk. -/
def omegaStepsD : List Nat := [0x16578528b409e2e211c0aafb0d4c2d3c5d254d0cecb150e19026552783f1b0f8b9c9d89d1d02dce0e0e199203412e100b04193c1503412e110c04193c17033f520e65767763503e090a29086e04afc29c100f415365788bcf8976635140c52e15141207ce170e190903c222af9e9db1c3c515140a0983027612645453412e24cd899cafccc23fc52c1918170d08cb170e0b026476520302053b6e0303412e54241405080dcb090b1302788b1c9eafb0c2c59c8919181716776766ca124f019e8b1b1a7ac9b1c8c4c6790b61011e9e8d8cc7b1c8c4c6096173028d7a1f1cc7c4c60761130221b1a09fb205a68502a08db37a2322201d08611502,
  0x8aebea03009cdbe903810178dae8037001afdce703930165d9e6035e01c2dde503a50152d8e4034c01c5e302b70140e2023a01d2dfe10317012ed7e1032a0124e00218018a9c78af65c252c53f0601dbdadcd9ddd8de12030154cbd8033d012cd702280120d60215011fd60213011ed60211011ad6020d0116d6020b0113d602090109d60205013f2c520b65c278af8b9c9e89b176c363c5503d06050403020124d5ce1c0e]
noncomputable def omegaSteps : List Nat := KernelLrat.unpackC 8 250 415 omegaStepsD

set_option maxHeartbeats 0 in
theorem omega_cert : SatGlue.checkL (familyCNF 11 3 (adjB E) []) omegaSteps = true := by decide +kernel

/-- The Grötzsch graph has clique number 2. -/
theorem cliqueNum_eq : grotzsch.cliqueNum = 2 := cliqueNum_eq_of_checkL edge01_ok omega_cert

/-- The Grötzsch graph is triangle-free. -/
theorem cliqueFree_three : grotzsch.CliqueFree 3 :=
  cliqueFree_of_unsat (SatGlue.checkL_sound _ _ omega_cert)

end GraphCert.Examples.Grotzsch
