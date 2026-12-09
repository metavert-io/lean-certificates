import CspPoly.Basic

/-!
# K3Siggers6

`K3` has no 6-ary polymorphism satisfying Siggers' identity `s(x, y, x, z, y, z) ≈ s(y, x, z, x, z, y)`
(Barto, Bulín, Krokhin and Opršal, J. ACM 2021, Def. 6.8 and the proof of Thm 6.9; re-derived here).
-/

namespace CspPoly.Examples.K3Siggers6

open CspPoly

def T : Template := digraph 3 3 (fun a b => decide (a ≠ b)) (fun a b => decide (a ≠ b))

def C : Cond := cond1 6 3 [siggers6]

def rs : List Reason := [.alo 0 [1, 2, 1, 0, 2, 0],
  .alo 0 [2, 1, 0, 1, 0, 2],
  .pol 0 0 [[1, 2], [2, 1], [1, 0], [0, 1], [2, 0], [0, 2]] [0, 0],
  .pol 0 0 [[1, 2], [2, 1], [1, 0], [0, 1], [2, 0], [0, 2]] [2, 2],
  .pol 0 0 [[2, 1], [1, 2], [0, 1], [1, 0], [0, 2], [2, 0]] [1, 1],
  .idn 0 [1, 2, 0] 0 true,
  .idn 0 [1, 2, 0] 0 false,
  .idn 0 [1, 2, 0] 2 true,
  .idn 0 [1, 2, 0] 2 false]

/-- Proof steps of `steps` (7 steps, 17 hints; CNF 9 clauses), packed 12 bits x 166 per chunk. -/
def stepsD : List Nat := [0x500f00e00300000100a00d00343000100200b00c003c2800100800c002433001009004002c2b00100700a002c2700100600300242f001]
noncomputable def steps : List Nat := KernelLrat.unpackC 12 166 37 stepsD

set_option maxHeartbeats 0 in
theorem rs_valid : rs.all (fun r => r.valid T C) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rs_cert : SatGlue.checkL (rs.map (fun r => r.clause T C)) steps = true := by decide +kernel

theorem rs_unsat : SatEncodings.Unsat (rs.map (fun r => r.clause T C)) :=
  SatGlue.checkL_sound _ steps rs_cert

/-- No 6-ary polymorphism of `K3` satisfies Siggers' identity. -/
theorem main : ¬ ∃ s : (Fin 6 → Fin 3) → Fin 3,
    (∀ x y : Fin 6 → Fin 3, (∀ k, x k ≠ y k) → s x ≠ s y) ∧
    ∀ x y z : Fin 3, s ![x, y, x, z, y, z] = s ![y, x, z, x, z, y] := by
  rintro ⟨s, hs, hsig⟩
  refine no_pol_of_unsat T (by decide) [siggers6] rs rs_valid rs_unsat ⟨s, ?_, ?_⟩
  · refine (isPol_digraph_iff s).2 ?_
    intro x y hxy
    have h := hs x y (fun k => by simpa [Fin.val_inj] using hxy k)
    simpa [Fin.val_inj] using h
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact (siggers6_holds_iff s).2 hsig

end CspPoly.Examples.K3Siggers6
