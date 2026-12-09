import GraphCert.Examples.Petersen
import GraphCert.Examples.Grotzsch

/-!
# Negative controls: the checkers reject bad certificates

Each line is a kernel computation that must come out `false`: a colouring table with a conflict, a table with a
colour out of range, a non-clique, a non-independent set, a non-homomorphism, a non-matching, and the accepted
LRAT proofs replayed against satisfiable CNFs (one colour more, one vertex fewer).
-/

namespace GraphCert.Test

open GraphCert SatEncodings GraphCert.Examples

/-- Colour 3 of the Grötzsch 4-colouring replaced by 2: two adjacent vertices clash. -/
theorem bad_col : colOK 11 3 Grotzsch.E [0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 2] = false := by decide +kernel

/-- A colour outside `[0, k)`. -/
theorem bad_range : colOK 10 2 Petersen.E [0, 1, 0, 1, 2, 1, 0, 1, 0, 1] = false := by decide +kernel

theorem bad_clique : cliqueOK 10 Petersen.E [0, 1, 2] = false := by decide +kernel

theorem bad_indep : indepOK 10 Petersen.E [0, 1] = false := by decide +kernel

theorem unsorted_indep : indepOK 10 Petersen.E [2, 0] = false := by decide +kernel

theorem bad_hom : homOK 10 5 Petersen.E Petersen.C5 [0, 1, 2, 3, 4, 0, 1, 2, 3, 4] = false := by decide +kernel

theorem bad_matching : pmOK 10 Petersen.E [1, 0, 3, 2, 9, 6, 5, 8, 7, 4] = false := by decide +kernel

/-- A perfect matching of the Petersen graph (the spokes) is accepted. -/
theorem spokes_matching : pmOK 10 Petersen.E [5, 6, 7, 8, 9, 0, 1, 2, 3, 4] = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- The 3-colouring refutation replayed against the (satisfiable) 4-colouring CNF. -/
theorem chi_cert_wrong_cnf : SatGlue.checkL (colorCNF 11 4 Grotzsch.E [0, 1]) Grotzsch.chiSteps = false := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The α ≤ 4 refutation replayed against "4 independent vertices" (satisfiable). -/
theorem alpha_cert_wrong_cnf :
    SatGlue.checkL (familyCNF 10 4 (indepCompat Petersen.E) []) Petersen.alphaSteps = false := by
  decide +kernel

end GraphCert.Test
