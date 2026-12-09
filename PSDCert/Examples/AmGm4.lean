import PSDCert.Basic

/-!
# AmGm4

`x⁴ + y⁴ + z⁴ + w⁴ ≥ 4xyzw` for all real `x, y, z, w`, as a sum of squares.
-/

namespace PSDCert.Examples.AmGm4

open PSDCert

set_option maxRecDepth 100000 in
/-- The certified polynomial. -/
def cP : Poly := [((1 : ℚ), [4, 0, 0, 0]), ((-4 : ℚ), [1, 1, 1, 1]), ((1 : ℚ), [0, 4, 0, 0]), ((1 : ℚ), [0, 0, 4, 0]), ((1 : ℚ), [0, 0, 0, 4])]

set_option maxRecDepth 100000 in
/-- The blocks `g, z, Q, L, d`. -/
def cBlocks : List Block := [⟨[((1 : ℚ), [0, 0, 0, 0])],
    [[2, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1], [0, 2, 0, 0], [0, 1, 1, 0], [0, 1, 0, 1], [0, 0, 2, 0], [0, 0, 1, 1], [0, 0, 0, 2]],
    [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ), (0 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2/3 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (2/3 : ℚ), (0 : ℚ), (-2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ), (0 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2/3 : ℚ), (0 : ℚ), (2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (-2/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2/3 : ℚ), (0 : ℚ)], [(-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ), (0 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (2/3 : ℚ), (8/9 : ℚ), (0 : ℚ), (0 : ℚ), (2/3 : ℚ), (0 : ℚ), (0 : ℚ)]⟩]

set_option maxRecDepth 100000 in
/-- The equality multipliers `(λ, h)`. -/
def cEqs : List (Poly × Poly) := []

theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel

/-- The certified inequality: the polynomial is nonnegative at every real point that satisfies the hypotheses
(if any). -/
theorem cert_nonneg (x y z w : ℝ) :
    0 ≤ (x^4 + y^4 + z^4 + w^4 - 4*x*y*z*w) := by
  have key := checkPsatzN_sound cert_ok (fun i => [x, y, z, w].getD i 0) ?_ ?_
  · have e : peval (fun i => [x, y, z, w].getD i 0) cP = (x^4 + y^4 + z^4 + w^4 - 4*x*y*z*w) := by
      simp [peval, mono, monoAt, cP]
      ring
    rwa [e] at key
  · intro bl hb
    simp only [cBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl <;> simp [peval, mono, monoAt] <;> positivity
  · intro m hm
    simp [cEqs] at hm

end PSDCert.Examples.AmGm4
