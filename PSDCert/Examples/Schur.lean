import PSDCert.Basic

/-!
# Schur

Schur's inequality (t = 1) for `a, b, c ≥ 0`, from a certificate for `(a + b + c)` times the Schur form.
-/

namespace PSDCert.Examples.Schur

open PSDCert

set_option maxRecDepth 100000 in
/-- The certified polynomial. -/
def cP : Poly := [((1 : ℚ), [4, 0, 0]), ((-2 : ℚ), [2, 2, 0]), ((1 : ℚ), [2, 1, 1]), ((-2 : ℚ), [2, 0, 2]), ((1 : ℚ), [1, 2, 1]), ((1 : ℚ), [1, 1, 2]), ((1 : ℚ), [0, 4, 0]), ((-2 : ℚ), [0, 2, 2]), ((1 : ℚ), [0, 0, 4])]

set_option maxRecDepth 100000 in
/-- The blocks `g, z, Q, L, d`. -/
def cBlocks : List Block := [⟨[((1 : ℚ), [0, 0, 0])],
    [[2, 0, 0], [1, 1, 0], [1, 0, 1], [0, 2, 0], [0, 1, 1], [0, 0, 2]],
    [[(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ), (1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ), (1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ), (-1/2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (3/4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]⟩,
  ⟨[((1 : ℚ), [1, 1, 0])],
    [[1, 0, 0], [0, 1, 0]],
    [[(1 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (0 : ℚ)]⟩,
  ⟨[((1 : ℚ), [1, 0, 1])],
    [[1, 0, 0], [0, 0, 1]],
    [[(1 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (0 : ℚ)]⟩,
  ⟨[((1 : ℚ), [0, 1, 1])],
    [[0, 1, 0], [0, 0, 1]],
    [[(1 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]],
    [[(1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]],
    [(1 : ℚ), (0 : ℚ)]⟩]

set_option maxRecDepth 100000 in
/-- The equality multipliers `(λ, h)`. -/
def cEqs : List (Poly × Poly) := []

theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel

/-- The certified inequality: the polynomial is nonnegative at every real point that satisfies the hypotheses
(if any). -/
theorem cert_nonneg (a b c : ℝ) (hg0 : 0 ≤ a) (hg1 : 0 ≤ b) (hg2 : 0 ≤ c) :
    0 ≤ (a+b+c) * (a*(a-b)*(a-c) + b*(b-a)*(b-c) + c*(c-a)*(c-b)) := by
  have key := checkPsatzN_sound cert_ok (fun i => [a, b, c].getD i 0) ?_ ?_
  · have e : peval (fun i => [a, b, c].getD i 0) cP = (a+b+c) * (a*(a-b)*(a-c) + b*(b-a)*(b-c) + c*(c-a)*(c-b)) := by
      simp [peval, mono, monoAt, cP]
      ring
    rwa [e] at key
  · intro bl hb
    simp only [cBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [peval, mono, monoAt] <;> positivity
  · intro m hm
    simp [cEqs] at hm

end PSDCert.Examples.Schur

namespace PSDCert.Examples.Schur

/-- Schur's inequality, t = 1, from the certificate for `(a + b + c) * S`. -/
theorem schur (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a*(a-b)*(a-c) + b*(b-a)*(b-c) + c*(c-a)*(c-b) := by
  have h := cert_nonneg a b c ha hb hc
  rcases (add_nonneg (add_nonneg ha hb) hc).eq_or_lt with h0 | hpos
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    have h3 : c = 0 := by linarith
    subst h1 h2 h3
    norm_num
  · by_contra hneg
    push Not at hneg
    nlinarith

end PSDCert.Examples.Schur
