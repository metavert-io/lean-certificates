import CspPoly.Basic

/-!
# C2ppHM4

`Pol(C₂^{++})` satisfies HM(4), by explicit operation tables (F. Starke, thesis Ch. 7, "verified by computer";
re-derived here). With `C202NotHM4` this certifies Starke's separating condition on both sides.
-/

namespace CspPoly.Examples.C2ppHM4

open CspPoly

def T : Template := digraph 4 4 (fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)]))
  (fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)]))

def C : Cond := hm 4

def tab : List (List ℕ) := [[0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3],
  [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 1, 2, 3],
  [0, 1, 2, 3, 0, 0, 2, 3, 2, 2, 2, 3, 3, 3, 3, 3, 1, 1, 2, 3, 0, 1, 2, 3, 2, 2, 2, 3, 3, 3, 3, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  [0, 0, 2, 3, 0, 0, 2, 3, 0, 0, 0, 3, 0, 0, 0, 0, 1, 1, 2, 3, 1, 1, 2, 3, 1, 1, 1, 3, 1, 1, 1, 1, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]]

set_option maxHeartbeats 0 in
theorem tab_ok : checkTab T C tab = true := by decide +kernel

/-- Pol(C_2^{++}) satisfies HM(4) (F. Starke, thesis Ch. 7, "verified by computer"): an explicit witness. -/
theorem main : ∃ G, Solves T C G := exists_solves_of_checkTab T C tab tab_ok

end CspPoly.Examples.C2ppHM4
