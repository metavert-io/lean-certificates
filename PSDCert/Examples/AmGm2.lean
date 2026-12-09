import PSDCert.Basic

/-!
# AmGm2

`x⁴ + y⁴ + 2 ≥ 4xy` for all real `x, y` (AM–GM for `x⁴, y⁴, 1, 1`), as a sum of squares.
-/

namespace PSDCert.Examples.AmGm2

open PSDCert

set_option maxRecDepth 100000 in
/-- The certified polynomial. -/
def cP : Poly := [((2 : ℚ), [0, 0]), ((-4 : ℚ), [1, 1]), ((1 : ℚ), [4, 0]), ((1 : ℚ), [0, 4])]

set_option maxRecDepth 100000 in
/-- The blocks `g, z, Q, L, d`. -/
def cBlocks : List Block := [⟨[((1 : ℚ), [0, 0])],
    [[0, 0], [1, 0], [0, 1], [2, 0], [1, 1], [0, 2]],
    [[(2 : ℚ), (0 : ℚ), (0 : ℚ), (-53/80 : ℚ), (-27/40 : ℚ), (-53/80 : ℚ)], [(0 : ℚ), (53/40 : ℚ), (-53/40 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-53/40 : ℚ), (53/40 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-53/80 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-27/80 : ℚ)], [(-27/40 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (27/40 : ℚ), (0 : ℚ)], [(-53/80 : ℚ), (0 : ℚ), (0 : ℚ), (-27/80 : ℚ), (0 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-53/160 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-27/80 : ℚ), (0 : ℚ), (0 : ℚ), (-2862/9991 : ℚ), (1 : ℚ)], [(-53/160 : ℚ), (0 : ℚ), (0 : ℚ), (-7129/9991 : ℚ), (-1 : ℚ), (1 : ℚ)]],
    [(2 : ℚ), (53/40 : ℚ), (0 : ℚ), (9991/12800 : ℚ), (153117/399640 : ℚ), (0 : ℚ)]⟩]

set_option maxRecDepth 100000 in
/-- The equality multipliers `(λ, h)`. -/
def cEqs : List (Poly × Poly) := []

theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel

/-- The certified inequality: the polynomial is nonnegative at every real point that satisfies the hypotheses
(if any). -/
theorem cert_nonneg (x y : ℝ) :
    0 ≤ (x^4 + y^4 + 2 - 4*x*y) := by
  have key := checkPsatzN_sound cert_ok (fun i => [x, y].getD i 0) ?_ ?_
  · have e : peval (fun i => [x, y].getD i 0) cP = (x^4 + y^4 + 2 - 4*x*y) := by
      simp [peval, mono, monoAt, cP]
      ring
    rwa [e] at key
  · intro bl hb
    simp only [cBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl <;> simp [peval, mono, monoAt] <;> positivity
  · intro m hm
    simp [cEqs] at hm

end PSDCert.Examples.AmGm2
