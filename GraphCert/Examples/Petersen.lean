import GraphCert.ColorCnf
import GraphCert.HomCnf
import GraphCert.IndepCnf

/-!
# Example: the Petersen graph

`petersen = ofEdges 10 E`: the outer 5-cycle `0 … 4`, the spokes `i — i + 5` and the inner pentagram
`5 + i — 5 + (i + 2) % 5`. Proved here, each from a certificate the kernel checks:

* `chromaticNumber_eq`: χ = 3. A 3-colouring table, and an LRAT refutation of `colorCNF 10 2 E [0, 1]`
  (2-colourings with the edge `0 — 1` precoloured);
* `indepNum_eq`: α = 4. An independent set of 4 vertices, and an LRAT refutation of "5 pairwise non-adjacent
  vertices" (`familyCNF 10 5 (indepCompat E) []`);
* `no_hom_C5`: there is no homomorphism to the 5-cycle (an LRAT refutation of `homCNF 10 5 E C5`);
* `kneser_chromaticNumber`, `kneser_indepNum`: the same values for the Kneser graph K(5, 2) (2-subsets of
  `Fin 5`, adjacent when disjoint), through an isomorphism checked by `decide`.

The certificates were produced by `tools/graphcert/graphcert.py certify` (CaDiCaL, lrat-trim, cake_lpr, lrat2lean.py);
none of those tools is trusted: the kernel replays each proof against the CNF that Lean generates.
-/

namespace GraphCert.Examples.Petersen

open GraphCert SatEncodings

def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]

/-- The Petersen graph. -/
abbrev petersen : SimpleGraph (Fin 10) := ofEdges 10 E

/-! ## Chromatic number 3 -/

def col3 : List ℕ := [0, 1, 0, 2, 1, 1, 2, 2, 0, 0]

/-- Proof steps of `chiSteps` (7 steps, 15 hints; CNF 42 clauses), packed 6 bits x 333 per chunk. -/
def chiStepsD : List Nat := [0x4bf00c03ee08f052b424410ec08a045ac25013aa08d053a424c1]
noncomputable def chiSteps : List Nat := KernelLrat.unpackC 6 333 35 chiStepsD

theorem col3_ok : colOK 10 3 E col3 = true := by decide +kernel

theorem edge01_ok : cliqueOK 10 E [0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem chi_cert : SatGlue.checkL (colorCNF 10 2 E [0, 1]) chiSteps = true := by decide +kernel

/-- The Petersen graph has chromatic number 3. -/
theorem chromaticNumber_eq : petersen.chromaticNumber = 3 :=
  chromaticNumber_eq_of_checkL col3_ok chi_cert edge01_ok (by decide)

/-! ## Independence number 4 -/

def indep4 : List ℕ := [0, 2, 8, 9]

/-- Proof steps of `alphaSteps` (19 steps, 91 hints; CNF 109 clauses), packed 7 bits x 285 per chunk. -/
def alphaStepsD : List Nat := [0xd5cbf7f08006fd044c0def80b101a9d3d831c069fb05600c7efe81ce03aae8c17cbc861a068f805580c6ee0a601085d1235e4040274efaf6190808644b5775dc19b012004b1508800e0e60ad81d7c816503b7882de051160c416ae06ea2c6a57f670703c70addbca1502ea3ad1824554c23c76e165498259b813402542214011501]
noncomputable def alphaSteps : List Nat := KernelLrat.unpackC 7 285 148 alphaStepsD

theorem indep4_ok : indepOK 10 E indep4 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem alpha_cert : SatGlue.checkL (familyCNF 10 5 (indepCompat E) []) alphaSteps = true := by
  decide +kernel

/-- The Petersen graph has independence number 4. -/
theorem indepNum_eq : petersen.indepNum = 4 := indepNum_eq_of_checkL indep4_ok alpha_cert

/-! ## No homomorphism to the 5-cycle -/

/-- The 5-cycle. -/
def C5 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- Proof steps of `noC5Steps` (78 steps, 538 hints; CNF 235 clauses), packed 9 bits x 222 per chunk. -/
def noC5StepsD : List Nat := [0x1a2d269818aa4d01004aa5430968b005033e144087d3d9b8db6d0e0723a7bbe42a212d8080cac51b69b6dc0316c9e0201a08f229178c80c212880814c662a552cf5030b49a0201a00ee29178c80c21258080caa50b69b6dc0316c92020210c740576245168804bd1e6f1772813497081940204218f00af04822908974d28016652b8080ca750821e4041d015dad3693451e8d4325d34a06231d9a153295404033f9e054301b0184a4f0101d76b274ba9d6063296404065629410ef02359aad4483118ecd1c0f88210328acae03019e8e82c198d40c23248080eb9583a5d4eb03194a6020223d0c381f1040c2b2a8080891440e07c41030acb602,
  0x12067e2b950a28642d168a448304a010527536058501998af54822003e1f901e50884c1e16f50a094980204b65a4894522c0c251d808025c2b128964c030b46a020530580bf7a814bc490100cfc77150c06c061292c04054e2547c3f200184a5f0102994c9640215ead0340e010582405feef7a8404601019ecea2c198d40c23268080a99498ec783d0308cc2020093c9c058102158ab30968b03b1e0f5de0f1193076030525124cb663d40c511580812d4672190e880308c6a02042994aa402120983701825aacf4321d1006118e404077238c14ca64b2010fd7e2f174b304bedf2f742a1106f50a884020653a85a2d269818aa490101950a2,
  0x19d2090c880c3500804c65d28144a406188e404054da4a3b1e8f818ba0148c64045b00a4232022b8051f190115402468c808660122c64042f009123202168046f190107c02318c8083601174640419008120d0d7f4600a2800825b6d58ba391a8c0389c02d604819ecaa0445a2a8c46a3a1f1089c501e271c009ac09033e9588c46a3a21130509c704f018195aab8844c0a271c12c0603411f0562d1a0184e510102196c205449329802c4412d451a84824221a311a8e87bd42a271a8080ee8732d570be0316cc60200954a6562e17c0c35198093d0902c021c412110e1e09138dc0403409ec562d1a0184e4d010049c4d2c980c4061b8bc04d8,
  0x29eb2397cde7006002766c023180539360117c02058fc7a3b35028c002012411e67329a0185601314c4040b00982620204804b33101014020692cb65d30028d802096cb424121910187601634b0046100aba58021e805512c010e4032a958089801019f4e91a8dc700c4900ca0110094c9c0a4c24008067f3b46a371c0313c020549c90152661b0a3b1e8fc8dea0c1b12c049d0282a04cc65c763d1f91bd41651008195aab928106c382580c12d7]
noncomputable def noC5Steps : List Nat := KernelLrat.unpackC 9 222 821 noC5StepsD

set_option maxHeartbeats 0 in
theorem noC5_cert : SatGlue.checkL (homCNF 10 5 E C5) noC5Steps = true := by decide +kernel

/-- There is no graph homomorphism from the Petersen graph to the 5-cycle. -/
theorem no_hom_C5 : IsEmpty (petersen →g ofEdges 5 C5) := isEmpty_hom_of_checkL noC5_cert

/-! ## The Kneser graph K(5, 2) -/

/-- The 2-element subsets of `Fin 5`. -/
abbrev Pair : Type := {s : Finset (Fin 5) // s.card = 2}

/-- The Kneser graph K(5, 2): two 2-subsets are adjacent when they are disjoint. -/
def kneser52 : SimpleGraph Pair where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have hc := s.2
    rw [disjoint_self.mp h] at hc
    simp at hc⟩

instance : DecidableRel kneser52.Adj := fun s t => inferInstanceAs (Decidable (Disjoint s.1 t.1))

/-- The labels of the vertices of `petersen`: outer `i ↦ {2i, 2i+1}`, inner `5 + i ↦ {2i+2, 2i+4}` (mod 5). -/
def label : Fin 10 → Finset (Fin 5) :=
  ![{0, 1}, {2, 3}, {4, 0}, {1, 2}, {3, 4}, {2, 4}, {4, 1}, {1, 3}, {3, 0}, {0, 2}]

theorem label_card : ∀ i, (label i).card = 2 := by decide

/-- The labelling as a map to the vertices of K(5, 2). -/
def toPair (i : Fin 10) : Pair := ⟨label i, label_card i⟩

theorem toPair_bijective : Function.Bijective toPair := by decide

theorem toPair_adj : ∀ a b, kneser52.Adj (toPair a) (toPair b) ↔ petersen.Adj a b := by decide

/-- `petersen` is isomorphic to K(5, 2). -/
noncomputable def kneserIso : petersen ≃g kneser52 := isoOfBijective toPair toPair_bijective toPair_adj

/-- The Kneser graph K(5, 2) has chromatic number 3. -/
theorem kneser_chromaticNumber : kneser52.chromaticNumber = 3 :=
  (SimpleGraph.chromaticNumber_congr kneserIso).symm.trans chromaticNumber_eq

/-- The Kneser graph K(5, 2) has independence number 4. -/
theorem kneser_indepNum : kneser52.indepNum = 4 := (indepNum_congr kneserIso).symm.trans indepNum_eq

end GraphCert.Examples.Petersen
