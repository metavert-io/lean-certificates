import PSDCert.Basic

/-!
# Motzkin

`x⁴y² + x²y⁴ + 8 − 6x²y² ≥ 0` (Motzkin's form at `z = √2`, which is not a sum of squares). The certificate is for
`(x² + y² + 2)` times the form; its Gram matrix is singular, and was found with facial reduction.
-/

namespace PSDCert.Examples.Motzkin

open PSDCert

set_option maxRecDepth 100000 in
/-- The certified polynomial. -/
def cP : Poly := [((16 : ℚ), [0, 0]), ((8 : ℚ), [2, 0]), ((8 : ℚ), [0, 2]), ((-12 : ℚ), [2, 2]), ((-4 : ℚ), [4, 2]), ((-4 : ℚ), [2, 4]), ((1 : ℚ), [6, 2]), ((2 : ℚ), [4, 4]), ((1 : ℚ), [2, 6])]

set_option maxRecDepth 100000 in
/-- The blocks `g, z, Q, L, d`. -/
def cBlocks : List Block := [⟨[((1 : ℚ), [0, 0])],
    [[0, 0], [1, 0], [0, 1], [1, 1], [2, 1], [1, 2], [3, 1], [2, 2], [1, 3]],
    [[(16 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)], [(0 : ℚ), (8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (8 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (12 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (-3 : ℚ)], [(0 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1/2 : ℚ)], [(-4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)]],
    [(16 : ℚ), (8 : ℚ), (8 : ℚ), (12 : ℚ), (0 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ), (0 : ℚ)]⟩]

set_option maxRecDepth 100000 in
/-- The equality multipliers `(λ, h)`. -/
def cEqs : List (Poly × Poly) := []

theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel

/-- The certified inequality: the polynomial is nonnegative at every real point that satisfies the hypotheses
(if any). -/
theorem cert_nonneg (x y : ℝ) :
    0 ≤ (x^2 + y^2 + 2) * (x^4*y^2 + x^2*y^4 + 8 - 6*x^2*y^2) := by
  have key := checkPsatzN_sound cert_ok (fun i => [x, y].getD i 0) ?_ ?_
  · have e : peval (fun i => [x, y].getD i 0) cP = (x^2 + y^2 + 2) * (x^4*y^2 + x^2*y^4 + 8 - 6*x^2*y^2) := by
      simp [peval, mono, monoAt, cP]
      ring
    rwa [e] at key
  · intro bl hb
    simp only [cBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl <;> simp [peval, mono, monoAt] <;> positivity
  · intro m hm
    simp [cEqs] at hm

end PSDCert.Examples.Motzkin

namespace PSDCert.Examples.Motzkin

/-- The Motzkin-type form at `z = √2` is nonnegative (it is not a sum of squares itself; the
certificate is for `(x² + y² + 2) * M`, found by numerical facial reduction). -/
theorem motzkin (x y : ℝ) : 0 ≤ x^4*y^2 + x^2*y^4 + 8 - 6*x^2*y^2 := by
  have h := cert_nonneg x y
  have hpos : 0 < x^2 + y^2 + 2 := by positivity
  by_contra hneg
  push Not at hneg
  nlinarith

end PSDCert.Examples.Motzkin
