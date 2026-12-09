import CspPoly.Basic

/-!
# K3Siggers4

`K3` has no 4-ary polymorphism satisfying Siggers' identity `s(a, r, e, a) ≈ s(r, a, r, e)`
(Siggers 2010, in the form of Kearnes, Marković and McKenzie 2014; re-derived here).
-/

namespace CspPoly.Examples.K3Siggers4

open CspPoly

def T : Template := digraph 3 3 (fun a b => decide (a ≠ b)) (fun a b => decide (a ≠ b))

def C : Cond := cond1 4 3 [siggers4]

def rs : List Reason := [.alo 0 [1, 2, 1, 0],
  .alo 0 [2, 1, 0, 2],
  .pol 0 0 [[1, 2], [2, 1], [1, 0], [0, 2]] [1, 1],
  .pol 0 0 [[1, 2], [2, 1], [1, 0], [0, 2]] [2, 2],
  .pol 0 0 [[2, 1], [1, 2], [0, 1], [2, 0]] [0, 0],
  .idn 0 [2, 1, 0] 1 true,
  .idn 0 [2, 1, 0] 1 false,
  .idn 0 [2, 1, 0] 2 true,
  .idn 0 [2, 1, 0] 2 false]

/-- Proof steps of `steps` (7 steps, 17 hints; CNF 9 clauses), packed 9 bits x 222 per chunk. -/
def stepsD : List Nat := [0x10583c1c04000141a02318040e0c011940202050300764008180602b3804120a0119c02080200ad201]
noncomputable def steps : List Nat := KernelLrat.unpackC 9 222 37 stepsD

set_option maxHeartbeats 0 in
theorem rs_valid : rs.all (fun r => r.valid T C) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rs_cert : SatGlue.checkL (rs.map (fun r => r.clause T C)) steps = true := by decide +kernel

theorem rs_unsat : SatEncodings.Unsat (rs.map (fun r => r.clause T C)) :=
  SatGlue.checkL_sound _ steps rs_cert

/-- No 4-ary polymorphism of `K3` satisfies Siggers' identity. -/
theorem main : ¬ ∃ s : (Fin 4 → Fin 3) → Fin 3,
    (∀ x y : Fin 4 → Fin 3, (∀ k, x k ≠ y k) → s x ≠ s y) ∧
    ∀ a r e : Fin 3, s ![a, r, e, a] = s ![r, a, r, e] := by
  rintro ⟨s, hs, hsig⟩
  refine no_pol_of_unsat T (by decide) [siggers4] rs rs_valid rs_unsat ⟨s, ?_, ?_⟩
  · refine (isPol_digraph_iff s).2 ?_
    intro x y hxy
    have h := hs x y (fun k => by simpa [Fin.val_inj] using hxy k)
    simpa [Fin.val_inj] using h
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact (siggers4_holds_iff s).2 hsig

end CspPoly.Examples.K3Siggers4
