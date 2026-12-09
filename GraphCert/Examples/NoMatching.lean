import GraphCert.Barrier

/-!
# Example: a cubic graph with no perfect matching

`cubic16 = ofEdges 16 E`: a centre `0` joined to three blocks; each block is `K₄` minus an edge plus a vertex
joined to the centre and to the two ends of the missing edge. It is cubic (every vertex has degree 3) and has
bridges (by Petersen's theorem a bridgeless cubic graph always has a perfect matching). Certificate: the barrier
`[0]`; removing it leaves three odd blocks (5 vertices each), and `3 > 1`.
-/

namespace GraphCert.Examples.NoMatching

open GraphCert

/-- The edge list of `cubic16`: the centre `0`, then the three blocks `1 … 5`, `6 … 10` and `11 … 15`. -/
def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (0, 6), (6, 7), (6, 8), (7, 9), (7, 10), (8, 9), (8, 10), (9, 10), (0, 11), (11, 12), (11, 13), (12, 14), (12, 15), (13, 14), (13, 15), (14, 15)]

/-- The 16-vertex cubic graph with no perfect matching. -/
abbrev cubic16 : SimpleGraph (Fin 16) := ofEdges 16 E

/-- `cubic16` is cubic: every vertex has degree 3. -/
theorem cubic : ∀ v : Fin 16, cubic16.degree v = 3 := by decide

/-- The labels of the certificate: `0` for the centre (the barrier), then one label per block. -/
def lab : List ℕ := [0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]

/-- The kernel checks the barrier certificate: the barrier `[0]` and the three odd label classes `1, 2, 3`. -/
theorem barrier_ok : barrierOK 16 E [0] lab [1, 2, 3] = true := by decide +kernel

/-- **The theorem**: the cubic graph `cubic16` has no perfect matching. -/
theorem no_perfectMatching : ¬ ∃ M : cubic16.Subgraph, M.IsPerfectMatching :=
  not_perfectMatching_of_barrierOK barrier_ok

/-- The claw `K₁,₃` (the smallest example): the barrier is the centre. -/
theorem claw_no_perfectMatching : ¬ ∃ M : (ofEdges 4 [(0, 1), (0, 2), (0, 3)]).Subgraph, M.IsPerfectMatching :=
  not_perfectMatching_of_barrierOK (S := [0]) (lab := [0, 1, 2, 3]) (odd := [1, 2, 3]) (by decide +kernel)

/-- Control: the Petersen graph has a perfect matching, so no barrier certificate can pass; this one fails. -/
theorem petersen_fake_barrier :
    barrierOK 10 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 7), (6, 8),
      (7, 9), (8, 5), (9, 6)] [0] [0, 1, 1, 1, 1, 1, 1, 1, 1, 1] [1] = false := by decide +kernel

end GraphCert.Examples.NoMatching
