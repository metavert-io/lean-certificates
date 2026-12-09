import CspPoly.Basic

/-!
# C202NotHM4

`Pol(C₂^{0,2})` does not satisfy the Hagemann–Mitschke chain HM(4) (F. Starke, PhD thesis, arXiv 2402.16729,
Ch. 7; re-derived here).
-/

namespace CspPoly.Examples.C202NotHM4

open CspPoly

def T : Template := digraph 4 4 (fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)])) (fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]))

def C : Cond := hm 4

def rs : List Reason := [.alo 0 [0, 0, 0],
  .alo 0 [1, 1, 1],
  .alo 1 [0, 0, 1],
  .alo 1 [1, 2, 2],
  .alo 3 [2, 0, 0],
  .alo 3 [3, 3, 1],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [0, 0],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [1, 1],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [2, 0],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [2, 1],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [2, 2],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [3, 0],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [3, 1],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [3, 2],
  .pol 0 0 [[0, 1], [0, 1], [0, 1]] [3, 3],
  .pol 0 0 [[0, 1], [0, 1], [0, 2]] [0, 0],
  .pol 0 0 [[0, 1], [0, 1], [0, 2]] [1, 1],
  .pol 0 0 [[1, 0], [1, 0], [1, 0]] [2, 0],
  .pol 0 0 [[1, 0], [1, 0], [1, 0]] [2, 1],
  .pol 0 0 [[1, 0], [1, 0], [1, 0]] [3, 0],
  .pol 0 0 [[1, 0], [1, 0], [1, 0]] [3, 1],
  .pol 0 0 [[1, 0], [1, 0], [1, 0]] [3, 2],
  .pol 0 0 [[1, 0], [1, 3], [2, 3]] [2, 0],
  .pol 0 0 [[1, 0], [1, 3], [2, 3]] [2, 1],
  .pol 0 0 [[1, 0], [1, 3], [2, 3]] [3, 0],
  .pol 0 0 [[1, 0], [1, 3], [2, 3]] [3, 1],
  .pol 1 0 [[0, 1], [0, 2], [1, 2]] [0, 0],
  .pol 1 0 [[0, 1], [0, 2], [1, 2]] [1, 1],
  .pol 1 0 [[0, 1], [0, 2], [1, 2]] [2, 0],
  .pol 1 0 [[0, 1], [0, 2], [1, 2]] [2, 1],
  .pol 1 0 [[0, 1], [0, 2], [1, 2]] [3, 0],
  .pol 1 0 [[0, 1], [0, 2], [1, 2]] [3, 1],
  .pol 2 0 [[0, 2], [1, 2], [1, 0]] [0, 0],
  .pol 2 0 [[0, 2], [1, 2], [1, 0]] [1, 1],
  .pol 2 0 [[1, 2], [1, 2], [1, 0]] [0, 0],
  .pol 2 0 [[1, 2], [1, 2], [1, 0]] [1, 1],
  .pol 3 0 [[0, 3], [0, 3], [0, 1]] [0, 0],
  .pol 3 0 [[0, 3], [0, 3], [0, 1]] [1, 1],
  .pol 3 0 [[2, 3], [0, 3], [0, 1]] [2, 0],
  .pol 3 0 [[2, 3], [0, 3], [0, 1]] [2, 1],
  .pol 3 0 [[2, 3], [0, 3], [0, 1]] [3, 0],
  .pol 3 0 [[2, 3], [0, 3], [0, 1]] [3, 1],
  .idn 0 [0, 3] 0 true,
  .idn 0 [0, 3] 1 true,
  .idn 1 [0, 0] 0 true,
  .idn 1 [0, 0] 1 true,
  .idn 1 [1, 1] 0 true,
  .idn 1 [1, 1] 1 true,
  .idn 1 [1, 1] 2 false,
  .idn 1 [1, 1] 3 false,
  .idn 1 [1, 2] 0 false,
  .idn 1 [1, 2] 1 false,
  .idn 1 [1, 2] 2 false,
  .idn 1 [1, 2] 3 false,
  .idn 2 [0, 0] 0 true,
  .idn 2 [0, 0] 1 true,
  .idn 2 [0, 1] 0 true,
  .idn 2 [0, 1] 1 true,
  .idn 2 [1, 1] 0 true,
  .idn 2 [1, 1] 1 true,
  .idn 2 [1, 1] 2 false,
  .idn 2 [1, 1] 3 false,
  .idn 3 [0, 0] 0 true,
  .idn 3 [0, 0] 1 true,
  .idn 3 [1, 1] 2 false,
  .idn 3 [1, 1] 3 false,
  .idn 3 [2, 0] 0 false,
  .idn 3 [2, 0] 1 false,
  .idn 4 [3, 1] 2 true,
  .idn 4 [3, 1] 3 true]

/-- Proof steps of `steps` (9 steps, 100 hints; CNF 70 clauses), packed 10 bits x 200 per chunk. -/
def stepsD : List Nat := [0x84e1344c12c050000f12802aa4010384a00aa70040d12802a94010304a00aa3004011204712404020010081602c0a0240501c01088440e8050a42700c430181f0741b1184508c26010421043b100360d43e0f42f0e01a060320c4340082e0b01504c110202701401084430e4050a82800c44018200781c1184509025010421043c0fc360d43e0f4300dc1905c320c4330082d0ac140481001c2700c01]
noncomputable def steps : List Nat := KernelLrat.unpackC 10 200 126 stepsD

set_option maxHeartbeats 0 in
theorem rs_valid : rs.all (fun r => r.valid T C) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rs_cert : SatGlue.checkL (rs.map (fun r => r.clause T C)) steps = true := by decide +kernel

theorem rs_unsat : SatEncodings.Unsat (rs.map (fun r => r.clause T C)) :=
  SatGlue.checkL_sound _ steps rs_cert

/-- Pol(C_2^{0,2}) does not satisfy HM(4) (F. Starke, thesis Ch. 7; C_2^{0,2} is not 4-braided). -/
theorem main : ¬ ∃ G, Solves T C G := not_solves T C rs rs_valid rs_unsat

end CspPoly.Examples.C202NotHM4
