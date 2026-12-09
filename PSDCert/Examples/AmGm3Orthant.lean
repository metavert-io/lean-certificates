import PSDCert.Basic

/-!
# AmGm3Orthant

`a³ + b³ + c³ ≥ 3abc` for `a, b, c ≥ 0`, by a Positivstellensatz certificate that uses the constraints.
-/

namespace PSDCert.Examples.AmGm3Orthant

open PSDCert

set_option maxRecDepth 100000 in
/-- The certified polynomial. -/
def cP : Poly := [((1 : ℚ), [3, 0, 0]), ((-3 : ℚ), [1, 1, 1]), ((1 : ℚ), [0, 3, 0]), ((1 : ℚ), [0, 0, 3])]

set_option maxRecDepth 100000 in
/-- The blocks `g, z, Q, L, d`. -/
def cBlocks : List Block := [⟨[((1 : ℚ), [1, 0, 0])],
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (3/4 : ℚ), (0 : ℚ)]⟩,
  ⟨[((1 : ℚ), [0, 1, 0])],
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (3/4 : ℚ), (0 : ℚ)]⟩,
  ⟨[((1 : ℚ), [0, 0, 1])],
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (3/4 : ℚ), (0 : ℚ)]⟩]

set_option maxRecDepth 100000 in
/-- The equality multipliers `(λ, h)`. -/
def cEqs : List (Poly × Poly) := []

theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel

/-- The certified inequality: the polynomial is nonnegative at every real point that satisfies the hypotheses
(if any). -/
theorem cert_nonneg (a b c : ℝ) (hg0 : 0 ≤ a) (hg1 : 0 ≤ b) (hg2 : 0 ≤ c) :
    0 ≤ (a^3 + b^3 + c^3 - 3*a*b*c) := by
  have key := checkPsatzN_sound cert_ok (fun i => [a, b, c].getD i 0) ?_ ?_
  · have e : peval (fun i => [a, b, c].getD i 0) cP = (a^3 + b^3 + c^3 - 3*a*b*c) := by
      simp [peval, mono, monoAt, cP]
      ring
    rwa [e] at key
  · intro bl hb
    simp only [cBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp [peval, mono, monoAt] <;> positivity
  · intro m hm
    simp [cEqs] at hm

end PSDCert.Examples.AmGm3Orthant
