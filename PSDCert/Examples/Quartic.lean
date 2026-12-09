import PSDCert.Basic

/-!
# Quartic

A binary quartic that is a sum of squares: `0 ≤ 2x⁴ + 2x³y − x²y² + 5y⁴` (an example of Parrilo's).
-/

namespace PSDCert.Examples.Quartic

open PSDCert

set_option maxRecDepth 100000 in
/-- The certified polynomial. -/
def cP : Poly := [((2 : ℚ), [4, 0]), ((2 : ℚ), [3, 1]), ((-1 : ℚ), [2, 2]), ((5 : ℚ), [0, 4])]

set_option maxRecDepth 100000 in
/-- The blocks `g, z, Q, L, d`. -/
def cBlocks : List Block := [⟨[((1 : ℚ), [0, 0])],
    [[2, 0], [1, 1], [0, 2]],
    [[(2 : ℚ), (1 : ℚ), (-5/3 : ℚ)], [(1 : ℚ), (7/3 : ℚ), (0 : ℚ)], [(-5/3 : ℚ), (0 : ℚ), (5 : ℚ)]],
    [[(1 : ℚ)], [(1/2 : ℚ), (1 : ℚ)], [(-5/6 : ℚ), (5/11 : ℚ), (1 : ℚ)]],
    [(2 : ℚ), (11/6 : ℚ), (320/99 : ℚ)]⟩]

set_option maxRecDepth 100000 in
/-- The equality multipliers `(λ, h)`. -/
def cEqs : List (Poly × Poly) := []

theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel

/-- The certified inequality: the polynomial is nonnegative at every real point that satisfies the hypotheses
(if any). -/
theorem cert_nonneg (x y : ℝ) :
    0 ≤ (2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4) := by
  have key := checkPsatzN_sound cert_ok (fun i => [x, y].getD i 0) ?_ ?_
  · have e : peval (fun i => [x, y].getD i 0) cP = (2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4) := by
      simp [peval, mono, monoAt, cP]
      ring
    rwa [e] at key
  · intro bl hb
    simp only [cBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl <;> simp [peval, mono, monoAt] <;> positivity
  · intro m hm
    simp [cEqs] at hm

end PSDCert.Examples.Quartic
