import PSDCert.Basic

/-!
# PepGradientDescent

Two steps of gradient descent with step `1/L` on an `L`-smooth convex function (`L = 1`) satisfy
`f(x₂) − f(x*) ≤ ‖x₀ − x*‖² / 10`, the tight rate `L‖x₀ − x*‖² / (4N + 2)` of Drori and Teboulle for `N = 2`. This is
a performance-estimation (PEP) proof with the PSD part checked by the kernel: the Gram certificate `S` (basis
`x0 - x*, g0, g1, g2`) passes `checkLDL`, and `PSDCert.inner_nonneg` turns that into `0 ≤ ∑ S_ab ⟪u a, u b⟫` for
the actual vectors. The hypotheses are the interpolation inequalities the proof uses.
-/

namespace PSDCert.Examples.PepGradientDescent

open PSDCert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram certificate `S` (exact, rank 3). -/
def cS : List (List ℚ) := [[1/10, -1/8, -5/24, -1/6], [-1/8, 1/4, 5/24, 1/6],
  [-5/24, 5/24, 2/3, 1/6], [-1/6, 1/6, 1/6, 1/2]]

/-- Its LDLᵀ factor. -/
def cL : List (List ℚ) := [[1, 0, 0, 0], [-5/4, 1, 0, 0], [-25/12, -5/9, 1, 0], [-5/3, -4/9, -1, 1]]

/-- Its pivots (one zero pivot: `S` is singular at the tight rate). -/
def cD : List ℚ := [1/10, 3/32, 11/54, 0]

theorem cert_ok : checkLDL 4 cS cL cD = true := by decide +kernel

/-- Unit case of N = 2 (L = 1), tau = 1/10. -/
theorem gd_unit_two (ys y0 y1 y2 g0 g1 g2 : E) (Fs F0 F1 F2 : ℝ) (h1 : y1 = y0 - g0)
    (h2 : y2 = y1 - g1)
    (hs0 : Fs ≥ F0 + inner ℝ g0 (ys - y0) + 1 / 2 * ‖g0‖ ^ 2)
    (hs1 : Fs ≥ F1 + inner ℝ g1 (ys - y1) + 1 / 2 * ‖g1‖ ^ 2)
    (hs2 : Fs ≥ F2 + inner ℝ g2 (ys - y2) + 1 / 2 * ‖g2‖ ^ 2)
    (h01 : F0 ≥ F1 + inner ℝ g1 (y0 - y1) + 1 / 2 * ‖g0 - g1‖ ^ 2)
    (h12 : F1 ≥ F2 + inner ℝ g2 (y1 - y2) + 1 / 2 * ‖g1 - g2‖ ^ 2) :
    F2 - Fs ≤ ‖y0 - ys‖ ^ 2 / 10 := by
  have hS := inner_nonneg cert_ok (Finset.range 4) (fun a => a) (fun a ha => Finset.mem_range.1 ha)
    (fun a => [y0 - ys, g0, g1, g2].getD a 0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hS
  norm_num [ent, cS] at hS
  subst h1 h2
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right] at *
  simp only [real_inner_comm ys y0, real_inner_comm ys g0, real_inner_comm ys g1,
    real_inner_comm ys g2, real_inner_comm y0 g0, real_inner_comm y0 g1, real_inner_comm y0 g2,
    real_inner_comm g0 g1, real_inner_comm g0 g2, real_inner_comm g1 g2] at *
  linear_combination (1 / 4 : ℝ) * hs0 + (5 / 12 : ℝ) * hs1 + (1 / 3 : ℝ) * hs2 +
    (1 / 4 : ℝ) * h01 + (2 / 3 : ℝ) * h12 + hS

end PSDCert.Examples.PepGradientDescent
