import Mathlib

/-!
# PSDCert: exact PSD and sum-of-squares certificates checked by the kernel

A certificate is rational data in list literals. One `Bool` checker per certificate kind runs in the
kernel (`decide +kernel`, nothing is evaluated natively), and one soundness lemma per kind, proved once
here, turns `check = true` into a real-valued statement. The data come from the Python pipeline in
`tools/sos/` (an SDP solve, rounding, exact projection and exact LDLᵀ); the checker never trusts it.

1. `checkLDL n Q L d`: `Q = L · diag d · Lᵀ` on the first `n` rows and columns and `d ≥ 0`.
   Gives `0 ≤ vᵀ Q v` (`quad_nonneg`), `0 ≤ ∑ Q_ab ⟪u a, u b⟫` for vectors in any real inner
   product space (`inner_nonneg`, the Gram-matrix form used by performance-estimation proofs), and
   `Matrix.PosSemidef` (`posSemidef_of_checkLDL`). `checkLDLPD` (unit lower-triangular `L`,
   `d > 0`) gives `Matrix.PosDef` (`posDef_of_checkLDLPD`).
2. Polynomials are lists of terms `(c, e)`, meaning `c * x 0 ^ e₀ * x 1 ^ e₁ * …` (`peval`).
   `checkPsatz p bs eqs S`: `p = ∑ g_b · z_bᵀ Q_b z_b + ∑ λ_j h_j` coefficient by coefficient over the
   support list `S`, and every `Q_b` passes `checkLDL`. Gives `0 ≤ p x` whenever every `g_b x ≥ 0`
   and every `h_j x = 0` (`checkPsatz_sound`). `checkSOS` is the one-block case (`p ≥ 0` on ℝⁿ).
3. `checkTheta`: a Lovász theta dual certificate. A PSD matrix `M` with `M_aa = t - 1` and
   `M_ab = -1` on non-adjacent pairs gives `|S| ≤ t` for every independent set (`theta_bound`).

Import `PSDCert.Basic` (it needs only Mathlib). Worked examples: `PSDCert.Examples.*`; `tools/sos/emit_lean.py`
writes the certificate sections.
-/

namespace PSDCert

open Finset

/-! ## 1. Loops -/

/-- `p 0 && p 1 && … && p (n - 1)`, by structural recursion on the bound. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · have hk' : k = n := by omega
        rw [hk']
        exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-! ## 2. Rational matrices and the LDLᵀ check -/

/-- Entry `(i, j)` of a matrix stored as a list of rows (`0` outside the lists). -/
def ent (A : List (List ℚ)) (i j : ℕ) : ℚ := (A.getD i []).getD j 0

/-- `∑ₖ a k * c k * b k` over three lists, stopping at the shortest. -/
def dot3 : List ℚ → List ℚ → List ℚ → ℚ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: _, _ :: _, [] => 0
  | a :: as, c :: cs, b :: bs => a * c * b + dot3 as cs bs

theorem dot3_eq : ∀ (c a b : List ℚ) (m : ℕ), c.length ≤ m →
    dot3 a c b = ∑ k ∈ range m, a.getD k 0 * c.getD k 0 * b.getD k 0
  | [], a, b, m, _ => by
    cases a <;> simp [dot3]
  | y :: cs, a, b, m, hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    cases a with
    | nil => simp [dot3]
    | cons x as =>
      cases b with
      | nil => simp [dot3]
      | cons z bs =>
        have hm' : cs.length ≤ m' := by simp at hm; omega
        simp only [dot3, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
        rw [dot3_eq cs as bs m' hm']
        ring

/-- The LDLᵀ check: every entry of `d` is `≥ 0` and `Q i j = ∑ₖ L i k * d k * L j k` for all
`i, j < n`. `L` need not be triangular or square: any factorization `Q = Σ dₖ lₖ lₖᵀ` works. -/
def checkLDL (n : ℕ) (Q L : List (List ℚ)) (d : List ℚ) : Bool :=
  d.all (fun t => decide (0 ≤ t)) &&
    allBelow (fun i => allBelow (fun j =>
      decide (ent Q i j = dot3 (L.getD i []) d (L.getD j []))) n) n

theorem getD_nonneg_of_all : ∀ (d : List ℚ), d.all (fun t => decide (0 ≤ t)) = true →
    ∀ k, 0 ≤ d.getD k 0
  | [], _, k => by simp
  | t :: d, h, k => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k => simpa using getD_nonneg_of_all d h.2 k

theorem d_nonneg_of_check {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) (k : ℕ) : 0 ≤ d.getD k 0 := by
  simp only [checkLDL, Bool.and_eq_true] at h
  exact getD_nonneg_of_all d h.1 k

theorem ent_eq_of_check {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ent Q i j = ∑ k ∈ range d.length, ent L i k * d.getD k 0 * ent L j k := by
  simp only [checkLDL, Bool.and_eq_true] at h
  have h2 := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h.2 i hi) j hj
  rw [decide_eq_true_eq] at h2
  rw [h2, dot3_eq d _ _ d.length le_rfl]
  rfl

theorem ent_symm_of_check {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ent Q i j = ent Q j i := by
  rw [ent_eq_of_check h hi hj, ent_eq_of_check h hj hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The expansion behind every PSD consequence: for any `β`,
`∑ Q_ab β a b = ∑ₖ dₖ ∑ L_ak L_bk β a b`. The index map `σ` lets the sums run over `Fin n`,
`range n` or any finset whose indices are `< n`. -/
theorem sum_ent_mul_eq {ι : Type*} {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) (s : Finset ι) (σ : ι → ℕ) (hσ : ∀ a ∈ s, σ a < n)
    (β : ι → ι → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, (ent Q (σ a) (σ b) : ℝ) * β a b =
      ∑ k ∈ range d.length, (d.getD k 0 : ℝ) *
        ∑ a ∈ s, ∑ b ∈ s, (ent L (σ a) k : ℝ) * (ent L (σ b) k : ℝ) * β a b := by
  have hQ : ∀ a ∈ s, ∀ b ∈ s, (ent Q (σ a) (σ b) : ℝ) =
      ∑ k ∈ range d.length, (ent L (σ a) k : ℝ) * (d.getD k 0 : ℝ) * (ent L (σ b) k : ℝ) := by
    intro a ha b hb
    rw [ent_eq_of_check h (hσ a ha) (hσ b hb)]
    push_cast
    rfl
  calc ∑ a ∈ s, ∑ b ∈ s, (ent Q (σ a) (σ b) : ℝ) * β a b
      = ∑ a ∈ s, ∑ b ∈ s, ∑ k ∈ range d.length,
          (ent L (σ a) k : ℝ) * (d.getD k 0 : ℝ) * (ent L (σ b) k : ℝ) * β a b := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        rw [hQ a ha b hb, Finset.sum_mul]
    _ = ∑ a ∈ s, ∑ k ∈ range d.length, ∑ b ∈ s,
          (ent L (σ a) k : ℝ) * (d.getD k 0 : ℝ) * (ent L (σ b) k : ℝ) * β a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_comm
    _ = ∑ k ∈ range d.length, ∑ a ∈ s, ∑ b ∈ s,
          (ent L (σ a) k : ℝ) * (d.getD k 0 : ℝ) * (ent L (σ b) k : ℝ) * β a b :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

/-- PSD as a quadratic form: `0 ≤ ∑ v a * Q_ab * v b`. -/
theorem quad_nonneg {ι : Type*} {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) (s : Finset ι) (σ : ι → ℕ) (hσ : ∀ a ∈ s, σ a < n)
    (v : ι → ℝ) : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, v a * (ent Q (σ a) (σ b) : ℝ) * v b := by
  have e : ∑ a ∈ s, ∑ b ∈ s, v a * (ent Q (σ a) (σ b) : ℝ) * v b =
      ∑ a ∈ s, ∑ b ∈ s, (ent Q (σ a) (σ b) : ℝ) * (v a * v b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, sum_ent_mul_eq h s σ hσ]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast d_nonneg_of_check h k) ?_
  have e2 : ∑ a ∈ s, ∑ b ∈ s, (ent L (σ a) k : ℝ) * (ent L (σ b) k : ℝ) * (v a * v b) =
      (∑ a ∈ s, (ent L (σ a) k : ℝ) * v a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e2]
  positivity

/-- PSD as a Gram matrix: for vectors `u a` in any real inner product space,
`0 ≤ ∑ Q_ab ⟪u a, u b⟫`. This is the form a performance-estimation (PEP) certificate needs. -/
theorem inner_nonneg {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) (s : Finset ι) (σ : ι → ℕ) (hσ : ∀ a ∈ s, σ a < n)
    (u : ι → E) : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (ent Q (σ a) (σ b) : ℝ) * inner ℝ (u a) (u b) := by
  rw [sum_ent_mul_eq h s σ hσ]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast d_nonneg_of_check h k) ?_
  have e2 : ∑ a ∈ s, ∑ b ∈ s, (ent L (σ a) k : ℝ) * (ent L (σ b) k : ℝ) * inner ℝ (u a) (u b) =
      ‖∑ a ∈ s, (ent L (σ a) k : ℝ) • u a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [e2]
  positivity

/-- The real `n × n` matrix of the first `n` rows and columns of `Q`. -/
def toMat (n : ℕ) (Q : List (List ℚ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (ent Q i j : ℝ)

theorem isHermitian_of_checkLDL {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) : (toMat n Q).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [toMat, ent_symm_of_check h j.isLt i.isLt]

theorem quad_toMat (n : ℕ) (Q : List (List ℚ)) (x : Fin n → ℝ) :
    dotProduct (star x) (Matrix.mulVec (toMat n Q) x) =
      ∑ a : Fin n, ∑ b : Fin n, x a * (ent Q a b : ℝ) * x b := by
  simp only [dotProduct, Matrix.mulVec, toMat, Matrix.of_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `checkLDL` gives Mathlib's `Matrix.PosSemidef`. -/
theorem posSemidef_of_checkLDL {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDL n Q L d = true) : (toMat n Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_of_checkLDL h) fun x => ?_
  rw [quad_toMat]
  exact quad_nonneg h Finset.univ (fun a : Fin n => (a : ℕ)) (fun a _ => a.isLt) x

/-- Positive definite certificate: `checkLDL`, `n` pivots all `> 0`, and `L` unit lower-triangular
(`L i i = 1`, `L a i = 0` for `a < i`). -/
def checkLDLPD (n : ℕ) (Q L : List (List ℚ)) (d : List ℚ) : Bool :=
  checkLDL n Q L d && decide (d.length = n) &&
    allBelow (fun i => decide (0 < d.getD i 0) && decide (ent L i i = 1) &&
      allBelow (fun a => decide (ent L a i = 0)) i) n

/-- `checkLDLPD` gives Mathlib's `Matrix.PosDef`. -/
theorem posDef_of_checkLDLPD {n : ℕ} {Q L : List (List ℚ)} {d : List ℚ}
    (h : checkLDLPD n Q L d = true) : (toMat n Q).PosDef := by
  simp only [checkLDLPD, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hlen⟩, htri⟩ := h
  have ht := (allBelow_iff _ _).1 htri
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_checkLDL hc) fun x hx => ?_
  rw [quad_toMat]
  have e : ∑ a : Fin n, ∑ b : Fin n, x a * (ent Q a b : ℝ) * x b =
      ∑ a : Fin n, ∑ b : Fin n, (ent Q a b : ℝ) * (x a * x b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e, sum_ent_mul_eq hc Finset.univ (fun a : Fin n => (a : ℕ)) (fun a _ => a.isLt), hlen]
  -- the last index `m` with `x m ≠ 0`
  have hne : (Finset.univ.filter fun a : Fin n => x a ≠ 0).Nonempty := by
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    exact ⟨a, by simp [ha]⟩
  set m := (Finset.univ.filter fun a : Fin n => x a ≠ 0).max' hne with hm
  have hxm : x m ≠ 0 := by
    have := Finset.max'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [hm]
    exact this
  have hzero : ∀ a : Fin n, m < a → x a = 0 := by
    intro a hma
    by_contra hxa
    have : a ≤ m := Finset.le_max' _ a (by simp [hxa])
    exact absurd hma (not_lt.2 this)
  have hcol : ∀ a : Fin n, ((ent L a m : ℚ) : ℝ) * x a = if a = m then x m else 0 := by
    intro a
    rcases lt_trichotomy a m with hlt | heq | hgt
    · have h0 : ent L a m = 0 :=
        of_decide_eq_true ((allBelow_iff _ _).1 (ht m m.isLt).2 a hlt)
      rw [if_neg (ne_of_lt hlt), h0]
      simp
    · rw [heq, if_pos rfl, (ht m m.isLt).1.2]
      simp
    · rw [if_neg (ne_of_gt hgt), hzero a hgt]
      simp
  have hterm : ∀ k ∈ range n, 0 ≤ (d.getD k 0 : ℝ) *
      ∑ a : Fin n, ∑ b : Fin n, (ent L a k : ℝ) * (ent L b k : ℝ) * (x a * x b) := by
    intro k _
    refine mul_nonneg (by exact_mod_cast d_nonneg_of_check hc k) ?_
    have e2 : ∑ a : Fin n, ∑ b : Fin n, (ent L a k : ℝ) * (ent L b k : ℝ) * (x a * x b) =
        (∑ a : Fin n, (ent L a k : ℝ) * x a) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e2]
    positivity
  have hmterm : 0 < (d.getD m 0 : ℝ) *
      ∑ a : Fin n, ∑ b : Fin n, (ent L a m : ℝ) * (ent L b m : ℝ) * (x a * x b) := by
    have e3 : ∑ a : Fin n, ∑ b : Fin n, (ent L a m : ℝ) * (ent L b m : ℝ) * (x a * x b) =
        x m ^ 2 := by
      have e4 : ∑ a : Fin n, ∑ b : Fin n, (ent L a m : ℝ) * (ent L b m : ℝ) * (x a * x b) =
          (∑ a : Fin n, (ent L a m : ℝ) * x a) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [e4, Finset.sum_congr rfl fun a _ => hcol a, Finset.sum_ite_eq']
      simp
    rw [e3]
    have hd : (0 : ℝ) < d.getD m 0 := by exact_mod_cast (ht m m.isLt).1.1
    positivity
  exact lt_of_lt_of_le hmterm (Finset.single_le_sum hterm (Finset.mem_range.2 m.isLt))

/-! ## 2b. Approximate Cholesky with a diagonally dominant remainder

Exact LDLᵀ makes the numbers grow with the size (the pivots are ratios of leading minors). For a
positive definite `Q` there is a cheaper certificate: a short dyadic rounding `R` of a floating-point
Cholesky factor, with the exact remainder `E = Q - R Rᵀ` diagonally dominant. -/

/-- `f 0 + f 1 + … + f (n - 1)`. -/
def sumBelow (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_eq (f : ℕ → ℚ) : ∀ n, sumBelow f n = ∑ k ∈ range n, f k
  | 0 => by simp [sumBelow]
  | n + 1 => by rw [sumBelow, sumBelow_eq f n, Finset.sum_range_succ]

/-- `∑ₖ a k * b k`, stopping at the shorter list. -/
def dot2 : List ℚ → List ℚ → ℚ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dot2 as bs

theorem dot2_eq : ∀ (a b : List ℚ) (m : ℕ), a.length ≤ m →
    dot2 a b = ∑ k ∈ range m, a.getD k 0 * b.getD k 0
  | [], b, m, _ => by simp [dot2]
  | x :: as, b, m, hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    cases b with
    | nil => simp [dot2]
    | cons y bs =>
      have hm' : as.length ≤ m' := by simp at hm; omega
      simp only [dot2, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      rw [dot2_eq as bs m' hm']
      ring

theorem length_getD_le : ∀ (R : List (List ℚ)) (i : ℕ), (R.getD i []).length ≤ (R.map List.length).sum
  | [], i => by simp
  | r :: rs, 0 => by simp
  | r :: rs, i + 1 => by
    have := length_getD_le rs i
    simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]
    omega

/-- The remainder `E = Q - R Rᵀ`, entry `(i, j)` (the rows of `R` are the factor's rows). -/
def remE (Q R : List (List ℚ)) (i j : ℕ) : ℚ := ent Q i j - dot2 (R.getD i []) (R.getD j [])

/-- `Q` is symmetric on `n × n` and `E = Q - R Rᵀ` is diagonally dominant there,
`∑_{j ≠ i} |E i j| ≤ E i i`; then `Q = R Rᵀ + E` is PSD. -/
def checkCholDD (n : ℕ) (Q R : List (List ℚ)) : Bool :=
  allBelow (fun i =>
    allBelow (fun j => decide (ent Q i j = ent Q j i)) n &&
      decide (sumBelow (fun j => if j = i then 0 else |remE Q R i j|) n ≤ remE Q R i i)) n

/-- A symmetric, diagonally dominant matrix with nonnegative diagonal is PSD. -/
theorem dd_quad_nonneg (n : ℕ) (E : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (hsym : ∀ i < n, ∀ j < n, E i j = E j i)
    (hdd : ∀ i < n, ∑ j ∈ range n, (if j = i then 0 else |E i j|) ≤ E i i) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * E i j * v j := by
  set off : ℕ → ℕ → ℝ := fun i j => if j = i then 0 else |E i j| with hoff
  have hterm : ∀ i ∈ range n, ∀ j ∈ range n,
      (if j = i then E i i * v i ^ 2 else 0) - off i j * (v i ^ 2 + v j ^ 2) / 2 ≤
        v i * E i j * v j := by
    intro i _ j _
    by_cases hji : j = i
    · rw [hji]
      have e : v i * E i i * v i = E i i * v i ^ 2 := by ring
      simp [hoff, e]
    · have h1 : |v i * E i j * v j| ≤ |E i j| * (v i ^ 2 + v j ^ 2) / 2 := by
        rw [abs_mul, abs_mul]
        have h2 := two_mul_le_add_sq |v i| |v j|
        rw [sq_abs, sq_abs] at h2
        have h3 : 0 ≤ |E i j| := abs_nonneg _
        nlinarith [abs_nonneg (v i), abs_nonneg (v j)]
      have h4 := neg_abs_le (v i * E i j * v j)
      simp only [hoff, hji, if_false]
      linarith
  have hswap : ∑ i ∈ range n, ∑ j ∈ range n, off i j * v j ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n, off i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    by_cases h : j = i
    · rw [h]
    · simp only [hoff, if_neg h, if_neg (Ne.symm h), hsym j (Finset.mem_range.1 hj) i
        (Finset.mem_range.1 hi)]
  have hlow : ∑ i ∈ range n, ∑ j ∈ range n,
      ((if j = i then E i i * v i ^ 2 else 0) - off i j * (v i ^ 2 + v j ^ 2) / 2) =
        ∑ i ∈ range n, v i ^ 2 * (E i i - ∑ j ∈ range n, off i j) := by
    have e1 : ∀ i ∈ range n, ∑ j ∈ range n,
        ((if j = i then E i i * v i ^ 2 else 0) - off i j * (v i ^ 2 + v j ^ 2) / 2) =
          E i i * v i ^ 2 - (∑ j ∈ range n, off i j * v i ^ 2 +
            ∑ j ∈ range n, off i j * v j ^ 2) / 2 := by
      intro i hi
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (range n) i, if_pos hi,
        ← Finset.sum_add_distrib, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, hswap, add_self_div_two, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, Finset.mul_sum]
    have e2 : ∑ j ∈ range n, off i j * v i ^ 2 = ∑ j ∈ range n, v i ^ 2 * off i j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e2]
    ring
  have hnn : 0 ≤ ∑ i ∈ range n, v i ^ 2 * (E i i - ∑ j ∈ range n, off i j) :=
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hdd i (Finset.mem_range.1 hi)))
  calc (0 : ℝ) ≤ _ := hnn
    _ = _ := hlow.symm
    _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj

/-- `Q = R Rᵀ + E` with `Q` symmetric and `E = Q - R Rᵀ` diagonally dominant on `range n` gives a
nonnegative quadratic form. -/
theorem quad_nonneg_of_dd {n : ℕ} {Q R : List (List ℚ)}
    (hsym : ∀ i < n, ∀ j < n, ent Q i j = ent Q j i)
    (hdd : ∀ i < n, ∑ j ∈ range n, (if j = i then 0 else |(remE Q R i j : ℝ)|) ≤ (remE Q R i i : ℝ))
    (v : ℕ → ℝ) : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j := by
  set m := (R.map List.length).sum
  set a : ℕ → ℕ → ℝ := fun i k => (((R.getD i []).getD k 0 : ℚ) : ℝ) with ha
  have hdot : ∀ i j, dot2 (R.getD i []) (R.getD j []) =
      ∑ k ∈ range m, (R.getD i []).getD k 0 * (R.getD j []).getD k 0 :=
    fun i j => dot2_eq _ _ m (length_getD_le R i)
  have hQ : ∀ i j, (ent Q i j : ℝ) = ∑ k ∈ range m, a i k * a j k + (remE Q R i j : ℝ) := by
    intro i j
    have e : ent Q i j = dot2 (R.getD i []) (R.getD j []) + remE Q R i j := by
      simp [remE]
    rw [e, hdot]
    push_cast
    rfl
  have e : ∑ i ∈ range n, ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j =
      ∑ k ∈ range m, (∑ i ∈ range n, a i k * v i) ^ 2 +
        ∑ i ∈ range n, ∑ j ∈ range n, v i * (remE Q R i j : ℝ) * v j := by
    have e1 : ∀ i j, v i * (ent Q i j : ℝ) * v j =
        ∑ k ∈ range m, (a i k * v i) * (a j k * v j) + v i * (remE Q R i j : ℝ) * v j := by
      intro i j
      rw [hQ, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [e1, Finset.sum_add_distrib]
    congr 1
    calc ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range m, (a i k * v i) * (a j k * v j)
        = ∑ i ∈ range n, ∑ k ∈ range m, ∑ j ∈ range n, (a i k * v i) * (a j k * v j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ range m, ∑ i ∈ range n, ∑ j ∈ range n, (a i k * v i) * (a j k * v j) :=
          Finset.sum_comm
      _ = ∑ k ∈ range m, (∑ i ∈ range n, a i k * v i) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [sq, Finset.sum_mul_sum]
  rw [e]
  refine add_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (dd_quad_nonneg n _ v ?_ ?_)
  · intro i hi j hj
    have hd : dot2 (R.getD i []) (R.getD j []) = dot2 (R.getD j []) (R.getD i []) := by
      rw [hdot, hdot]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp only [remE, hsym i hi j hj, hd]
  · exact hdd

/-- PSD from `checkCholDD`, as a quadratic form on `range n`. -/
theorem cholDD_quad_nonneg {n : ℕ} {Q R : List (List ℚ)} (h : checkCholDD n Q R = true)
    (v : ℕ → ℝ) : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j := by
  have hck := (allBelow_iff _ _).1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  refine quad_nonneg_of_dd (R := R) (fun i hi j hj => ?_) (fun i hi => ?_) v
  · exact of_decide_eq_true ((allBelow_iff _ _).1 (hck i hi).1 j hj)
  · have h2 := (hck i hi).2
    rw [sumBelow_eq] at h2
    have h3 : ((∑ j ∈ range n, (if j = i then 0 else |remE Q R i j|) : ℚ) : ℝ) ≤
        (remE Q R i i : ℝ) := by
      exact_mod_cast h2
    push_cast [apply_ite] at h3
    exact h3

/-! ### The same check in integer arithmetic

Kernel arithmetic on `ℚ` normalizes by `gcd` after every operation; on `ℤ` it does not. Measured on
`30 × 30` rows: 27,000 multiply-adds take 17.5 s over `ℚ` and 2.7 s over `ℤ`. `checkCholDDZ` scales `R`
and `Q` to integers once (by common denominators `D` and `q`) and runs the `n³` part over `ℤ`. -/

/-- `∑ₖ a k * b k` over `ℤ`, stopping at the shorter list. -/
def dotZ : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dotZ as bs

theorem dotZ_eq : ∀ (a b : List ℤ) (m : ℕ), a.length ≤ m →
    dotZ a b = ∑ k ∈ range m, a.getD k 0 * b.getD k 0
  | [], b, m, _ => by simp [dotZ]
  | x :: as, b, m, hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    cases b with
    | nil => simp [dotZ]
    | cons y bs =>
      have hm' : as.length ≤ m' := by simp at hm; omega
      simp only [dotZ, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      rw [dotZ_eq as bs m' hm']
      ring

/-- `f 0 + … + f (n - 1)` over `ℤ`. -/
def sumBelowZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumBelowZ f n + f n

theorem sumBelowZ_eq (f : ℕ → ℤ) : ∀ n, sumBelowZ f n = ∑ k ∈ range n, f k
  | 0 => by simp [sumBelowZ]
  | n + 1 => by rw [sumBelowZ, sumBelowZ_eq f n, Finset.sum_range_succ]

/-- A common multiple of the denominators of all entries (their `lcm`). -/
def lcmDen : List (List ℚ) → ℕ
  | [] => 1
  | r :: A => Nat.lcm (r.foldr (fun x acc => Nat.lcm x.den acc) 1) (lcmDen A)

/-- Every entry of the row times `D` is an integer. -/
def denRowOK (D : ℕ) : List ℚ → Bool
  | [] => true
  | x :: r => Nat.beq (x * D).den 1 && denRowOK D r

/-- Every entry of the matrix times `D` is an integer. -/
def denOK (D : ℕ) : List (List ℚ) → Bool
  | [] => true
  | r :: A => denRowOK D r && denOK D A

/-- The integer matrix `D • A` (exact when `denOK D A`). -/
def zMat (D : ℕ) : List (List ℚ) → List (List ℤ)
  | [] => []
  | r :: A => r.map (fun x : ℚ => (x * D).num) :: zMat D A

theorem den_of_denRowOK (D : ℕ) : ∀ (r : List ℚ) (k : ℕ), denRowOK D r = true →
    (r.getD k 0 * D).den = 1
  | [], k, _ => by simp
  | x :: r, 0, h => by
    simp only [denRowOK, Bool.and_eq_true] at h
    simpa using Nat.eq_of_beq_eq_true h.1
  | x :: r, k + 1, h => by
    simp only [denRowOK, Bool.and_eq_true] at h
    simpa using den_of_denRowOK D r k h.2

theorem den_of_denOK (D : ℕ) : ∀ (A : List (List ℚ)) (i k : ℕ), denOK D A = true →
    ((A.getD i []).getD k 0 * D).den = 1
  | [], i, k, _ => by simp
  | r :: A, 0, k, h => by
    simp only [denOK, Bool.and_eq_true] at h
    simpa using den_of_denRowOK D r k h.1
  | r :: A, i + 1, k, h => by
    simp only [denOK, Bool.and_eq_true] at h
    simpa using den_of_denOK D A i k h.2

theorem getD_map_num (D : ℕ) : ∀ (r : List ℚ) (k : ℕ),
    (r.map (fun x : ℚ => (x * D).num)).getD k 0 = (r.getD k 0 * D).num
  | [], k => by simp
  | x :: r, 0 => by simp
  | x :: r, k + 1 => by simpa using getD_map_num D r k

theorem getD_zMat (D : ℕ) : ∀ (A : List (List ℚ)) (i : ℕ),
    (zMat D A).getD i [] = (A.getD i []).map (fun x : ℚ => (x * D).num)
  | [], i => by simp [zMat]
  | r :: A, 0 => by simp [zMat]
  | r :: A, i + 1 => by simpa [zMat] using getD_zMat D A i

/-- The scaled remainder `q D² (Q - R Rᵀ)`, entry `(i, j)`, from `Rz = D R` and `Q`. -/
def remZ (Q : List (List ℚ)) (q D : ℕ) (Rz : List (List ℤ)) (i j : ℕ) : ℤ :=
  (ent Q i j * q).num * ((D : ℤ) * D) - (q : ℤ) * dotZ (Rz.getD i []) (Rz.getD j [])

/-- The `n³` part of `checkCholDDZ`, on the integer data. -/
def ddCoreZ (n : ℕ) (Q : List (List ℚ)) (q D : ℕ) (Rz : List (List ℤ)) : Bool :=
  allBelow (fun i =>
    allBelow (fun j => decide (ent Q i j = ent Q j i) && Nat.beq (ent Q i j * q).den 1) n &&
      decide (sumBelowZ (fun j => if j = i then 0 else |remZ Q q D Rz i j|) n ≤
        remZ Q q D Rz i i)) n

/-- `checkCholDD` in integer arithmetic: same data, same meaning, several times faster. -/
def checkCholDDZ (n : ℕ) (Q R : List (List ℚ)) : Bool :=
  Nat.blt 0 (lcmDen R) && Nat.blt 0 (lcmDen Q) && denOK (lcmDen R) R &&
    ddCoreZ n Q (lcmDen Q) (lcmDen R) (zMat (lcmDen R) R)

/-- PSD from `checkCholDDZ`, as a quadratic form on `range n`. -/
theorem cholDDZ_quad_nonneg {n : ℕ} {Q R : List (List ℚ)} (h : checkCholDDZ n Q R = true)
    (v : ℕ → ℝ) : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j := by
  simp only [checkCholDDZ, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hD, hq⟩, hden⟩, hcore⟩ := h
  set D := lcmDen R
  set q := lcmDen Q
  have hD0 : 0 < D := by simpa [Nat.blt_eq] using hD
  have hq0 : 0 < q := by simpa [Nat.blt_eq] using hq
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hck := (allBelow_iff _ _).1 hcore
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  have hrow : ∀ i < n, ∀ j < n, ent Q i j = ent Q j i ∧ (ent Q i j * q).den = 1 := by
    intro i hi j hj
    have := (allBelow_iff _ _).1 (hck i hi).1 j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, Nat.eq_of_beq_eq_true this.2⟩
  set m := (R.map List.length).sum
  -- the key relation: remZ = q D² remE
  have hkey : ∀ i < n, ∀ j < n, (remZ Q q D (zMat D R) i j : ℝ) = (q : ℝ) * D * D * (remE Q R i j : ℝ) := by
    intro i hi j hj
    have hQ : (((ent Q i j * q).num : ℚ) : ℝ) = (ent Q i j : ℝ) * q := by
      rw [Rat.coe_int_num_of_den_eq_one (hrow i hi j hj).2]
      push_cast
      ring
    have hlen : ((zMat D R).getD i []).length ≤ m := by
      rw [getD_zMat, List.length_map]
      exact length_getD_le R i
    have hz : ∀ i k, ((((zMat D R).getD i []).getD k 0 : ℤ) : ℝ) = ((R.getD i []).getD k 0 : ℝ) * D := by
      intro i k
      rw [getD_zMat, getD_map_num]
      have := Rat.coe_int_num_of_den_eq_one (den_of_denOK D R i k hden)
      have h2 : ((((R.getD i []).getD k 0 * D).num : ℚ) : ℝ) = (((R.getD i []).getD k 0 * D : ℚ) : ℝ) := by
        rw [this]
      push_cast at h2
      exact_mod_cast h2
    simp only [remZ, remE]
    rw [dotZ_eq _ _ m hlen, dot2_eq _ _ m (length_getD_le R i)]
    push_cast
    rw [show (((ent Q i j * q).num : ℤ) : ℝ) = (((ent Q i j * q).num : ℚ) : ℝ) by push_cast; rfl, hQ]
    simp only [hz, Finset.mul_sum]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      ring
  refine quad_nonneg_of_dd (R := R) (fun i hi j hj => (hrow i hi j hj).1) (fun i hi => ?_) v
  have h2 := (hck i hi).2
  rw [sumBelowZ_eq] at h2
  have h3 : ((∑ j ∈ range n, (if j = i then 0 else |remZ Q q D (zMat D R) i j|) : ℤ) : ℝ) ≤
      (remZ Q q D (zMat D R) i i : ℝ) := by
    exact_mod_cast h2
  push_cast [apply_ite] at h3
  have hc : (0 : ℝ) < q * D * D := by positivity
  rw [hkey i hi i hi] at h3
  have h4 : ∑ j ∈ range n, (if j = i then 0 else |(remZ Q q D (zMat D R) i j : ℝ)|) =
      (q * D * D) * ∑ j ∈ range n, (if j = i then 0 else |(remE Q R i j : ℝ)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hji : j = i
    · simp [hji]
    · rw [if_neg hji, if_neg hji, hkey i hi j (Finset.mem_range.1 hj), abs_mul,
        abs_of_pos hc]
  rw [h4] at h3
  exact le_of_mul_le_mul_left h3 hc

/-- `checkCholDDZ` gives Mathlib's `Matrix.PosSemidef`. -/
theorem posSemidef_of_checkCholDDZ {n : ℕ} {Q R : List (List ℚ)} (h : checkCholDDZ n Q R = true) :
    (toMat n Q).PosSemidef := by
  have hsym : ∀ i j : Fin n, ent Q j i = ent Q i j := by
    intro i j
    simp only [checkCholDDZ, Bool.and_eq_true] at h
    have hck := (allBelow_iff _ _).1 h.2 j j.isLt
    simp only [Bool.and_eq_true] at hck
    have := (allBelow_iff _ _).1 hck.1 i i.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [toMat, hsym i j]
  · rw [quad_toMat]
    set v : ℕ → ℝ := fun k => if hk : k < n then x ⟨k, hk⟩ else 0 with hv
    have hx : ∀ a : Fin n, x a = v a := fun a => by simp [hv, a.isLt]
    have e : ∑ a : Fin n, ∑ b : Fin n, x a * (ent Q a b : ℝ) * x b =
        ∑ i ∈ range n, ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun j => v a * (ent Q a j : ℝ) * v j)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hx a, hx b]
    rw [e]
    exact cholDDZ_quad_nonneg h v

/-- `checkCholDD` gives Mathlib's `Matrix.PosSemidef`. -/
theorem posSemidef_of_checkCholDD {n : ℕ} {Q R : List (List ℚ)} (h : checkCholDD n Q R = true) :
    (toMat n Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have hck := (allBelow_iff _ _).1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    have hs : ent Q j i = ent Q i j := of_decide_eq_true ((allBelow_iff _ _).1 (hck j j.isLt).1 i i.isLt)
    simp [toMat, hs]
  · rw [quad_toMat]
    set v : ℕ → ℝ := fun k => if hk : k < n then x ⟨k, hk⟩ else 0 with hv
    have hx : ∀ a : Fin n, x a = v a := fun a => by simp [hv, a.isLt]
    have e : ∑ a : Fin n, ∑ b : Fin n, x a * (ent Q a b : ℝ) * x b =
        ∑ i ∈ range n, ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, v i * (ent Q i j : ℝ) * v j)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun j => v a * (ent Q a j : ℝ) * v j)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hx a, hx b]
    rw [e]
    exact cholDD_quad_nonneg h v

/-! ## 3. Sparse polynomials -/

/-- `x k ^ e₀ * x (k + 1) ^ e₁ * …`. -/
def monoAt (x : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | k, a :: e => x k ^ a * monoAt x (k + 1) e

/-- The monomial with exponent list `e`: `x 0 ^ e₀ * x 1 ^ e₁ * …`. -/
def mono (x : ℕ → ℝ) (e : List ℕ) : ℝ := monoAt x 0 e

/-- Pointwise sum of exponent lists (a missing entry counts as `0`). -/
def addE : List ℕ → List ℕ → List ℕ
  | [], f => f
  | a :: e, [] => a :: e
  | a :: e, b :: f => (a + b) :: addE e f

theorem monoAt_addE (x : ℕ → ℝ) : ∀ (e f : List ℕ) (k : ℕ),
    monoAt x k (addE e f) = monoAt x k e * monoAt x k f
  | [], f, k => by simp [addE, monoAt]
  | a :: e, [], k => by simp [addE, monoAt]
  | a :: e, b :: f, k => by
    simp only [addE, monoAt, monoAt_addE x e f (k + 1), pow_add]
    ring

theorem mono_addE (x : ℕ → ℝ) (e f : List ℕ) : mono x (addE e f) = mono x e * mono x f :=
  monoAt_addE x e f 0

/-- A polynomial: a list of terms `(c, e)` meaning `c * mono x e`. Terms need not be merged or
sorted; equal exponent lists are compared exactly, so give every exponent list the same length. -/
abbrev Poly := List (ℚ × List ℕ)

/-- The value of a polynomial at `x`. -/
def peval (x : ℕ → ℝ) : Poly → ℝ
  | [] => 0
  | t :: P => (t.1 : ℝ) * mono x t.2 + peval x P

theorem peval_append (x : ℕ → ℝ) : ∀ P R : Poly, peval x (P ++ R) = peval x P + peval x R
  | [], R => by simp [peval]
  | t :: P, R => by
    simp only [List.cons_append, peval, peval_append x P R]
    ring

/-- Equality of exponent lists, entry by entry with `Nat.beq` (the kernel has a fast primitive for
`Nat.beq` on literals; `decide (e = f)` goes through `List.hasDecEq` and is several times slower). -/
def beqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.beq a b && beqL as bs

theorem beqL_iff : ∀ a b : List ℕ, beqL a b = true ↔ a = b
  | [], [] => by simp [beqL]
  | [], _ :: _ => by simp [beqL]
  | _ :: _, [] => by simp [beqL]
  | x :: as, y :: bs => by
    rw [beqL, Bool.and_eq_true, beqL_iff as bs, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.eq_of_beq_eq_true h1, h2⟩
    · rintro ⟨rfl, h2⟩
      exact ⟨Nat.beq_refl x, h2⟩

/-- The coefficient of the exponent list `e` (adds only the matching terms: rational additions are
the expensive kernel step). -/
def coeff (e : List ℕ) : Poly → ℚ
  | [] => 0
  | t :: P => if beqL t.2 e then t.1 + coeff e P else coeff e P

theorem coeff_cons (e : List ℕ) (t : ℚ × List ℕ) (P : Poly) :
    coeff e (t :: P) = (if t.2 = e then t.1 else 0) + coeff e P := by
  by_cases h : t.2 = e
  · rw [coeff, if_pos ((beqL_iff _ _).2 h), if_pos h]
  · have h' : beqL t.2 e = false := by
      rcases hb : beqL t.2 e with _ | _
      · rfl
      · exact absurd ((beqL_iff _ _).1 hb) h
    rw [coeff, h', if_neg h, zero_add]
    rfl

theorem peval_eq_sum_coeff (x : ℕ → ℝ) (S : Finset (List ℕ)) : ∀ P : Poly,
    (∀ t ∈ P, t.2 ∈ S) → peval x P = ∑ e ∈ S, (coeff e P : ℝ) * mono x e
  | [], _ => by simp [peval, coeff]
  | t :: P, h => by
    have ht : t.2 ∈ S := h t (by simp)
    have hP : ∀ u ∈ P, u.2 ∈ S := fun u hu => h u (by simp [hu])
    rw [peval, peval_eq_sum_coeff x S P hP]
    simp only [coeff_cons, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t.2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hn
      exact absurd ht hn

/-- `e ∈ S` for lists of exponent lists. -/
def memL (e : List ℕ) : List (List ℕ) → Bool
  | [] => false
  | f :: S => beqL f e || memL e S

theorem memL_iff (e : List ℕ) : ∀ S : List (List ℕ), memL e S = true ↔ e ∈ S
  | [] => by simp [memL]
  | f :: S => by
    rw [memL, Bool.or_eq_true, beqL_iff, memL_iff e S, List.mem_cons]
    exact ⟨fun h => h.imp (fun h' => h'.symm) id, fun h => h.imp (fun h' => h'.symm) id⟩

/-- `S` contains every exponent list of `P` and `R`, and `P`, `R` have equal coefficients at each
element of `S`. -/
def polyEq (S : List (List ℕ)) (P R : Poly) : Bool :=
  P.all (fun t => memL t.2 S) && R.all (fun t => memL t.2 S) &&
    S.all (fun e => decide (coeff e P = coeff e R))

/-- If `polyEq S P R` accepts, `P` and `R` take the same value at every point. -/
theorem polyEq_sound {S : List (List ℕ)} {P R : Poly} (h : polyEq S P R = true) (x : ℕ → ℝ) :
    peval x P = peval x R := by
  simp only [polyEq, Bool.and_eq_true, List.all_eq_true, memL_iff, decide_eq_true_eq] at h
  obtain ⟨⟨hP, hR⟩, hc⟩ := h
  rw [peval_eq_sum_coeff x S.toFinset P (fun t ht => List.mem_toFinset.2 (hP t ht)),
    peval_eq_sum_coeff x S.toFinset R (fun t ht => List.mem_toFinset.2 (hR t ht))]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hc e (List.mem_toFinset.1 he)]

/-! ### Identity by normal forms

`polyEq` costs `|S| × (number of terms)` comparisons. `polyEqN` sorts both sides instead (merge sort
with fuel), merges equal exponents and drops zeros, then compares the two lists: about
`T log T` comparisons and no support list. Soundness only uses that sorting permutes the terms; the
order (`leL`) matters only for completeness. -/

/-- Lexicographic `≤` on exponent lists. -/
def leL : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.blt a b || (Nat.beq a b && leL as bs)

/-- Merge two term lists by `leL` (structural on the fuel; on running out it appends). -/
def mergeF : ℕ → Poly → Poly → Poly
  | 0, P, R => P ++ R
  | _ + 1, [], R => R
  | _ + 1, s :: P, [] => s :: P
  | n + 1, s :: P, t :: R =>
    if leL s.2 t.2 then s :: mergeF n P (t :: R) else t :: mergeF n (s :: P) R

/-- Split a list into the terms at even and at odd positions. -/
def splitAlt : Poly → Poly × Poly
  | [] => ([], [])
  | [t] => ([t], [])
  | s :: t :: P => (s :: (splitAlt P).1, t :: (splitAlt P).2)

/-- Merge sort with fuel (fuel `≥ log₂` of the length suffices; the length is always enough). -/
def msortF : ℕ → Poly → Poly
  | 0, P => P
  | _ + 1, [] => []
  | _ + 1, [t] => [t]
  | n + 1, s :: t :: P =>
    mergeF (P.length + 2) (msortF n (splitAlt (s :: t :: P)).1) (msortF n (splitAlt (s :: t :: P)).2)

theorem mergeF_perm : ∀ (n : ℕ) (P R : Poly), (mergeF n P R).Perm (P ++ R)
  | 0, P, R => by simp [mergeF]
  | n + 1, [], R => by simp [mergeF]
  | n + 1, s :: P, [] => by simp [mergeF]
  | n + 1, s :: P, t :: R => by
    unfold mergeF
    split
    · exact (mergeF_perm n P (t :: R)).cons s
    · exact ((mergeF_perm n (s :: P) R).cons t).trans List.perm_middle.symm

theorem splitAlt_perm : ∀ P : Poly, ((splitAlt P).1 ++ (splitAlt P).2).Perm P
  | [] => by simp [splitAlt]
  | [t] => by simp [splitAlt]
  | s :: t :: P => by
    simp only [splitAlt, List.cons_append]
    exact (List.perm_middle.trans ((splitAlt_perm P).cons t)).cons s

theorem msortF_perm : ∀ (n : ℕ) (P : Poly), (msortF n P).Perm P
  | 0, P => by simp [msortF]
  | n + 1, [] => by simp [msortF]
  | n + 1, [t] => by simp [msortF]
  | n + 1, s :: t :: P => by
    rw [msortF]
    exact (mergeF_perm _ _ _).trans (((msortF_perm n _).append (msortF_perm n _)).trans
      (splitAlt_perm _))

theorem peval_perm {P R : Poly} (h : P.Perm R) (x : ℕ → ℝ) : peval x P = peval x R := by
  induction h with
  | nil => rfl
  | cons t _ ih => simp only [peval, ih]
  | swap s t P =>
    simp only [peval]
    ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Merge runs of equal exponents in a sorted list, starting from the accumulator `acc`. -/
def combineAcc (acc : ℚ × List ℕ) : Poly → Poly
  | [] => [acc]
  | t :: P => if beqL acc.2 t.2 then combineAcc (acc.1 + t.1, acc.2) P else acc :: combineAcc t P

theorem peval_combineAcc (x : ℕ → ℝ) : ∀ (acc : ℚ × List ℕ) (P : Poly),
    peval x (combineAcc acc P) = (acc.1 : ℝ) * mono x acc.2 + peval x P
  | acc, [] => by simp [combineAcc, peval]
  | acc, t :: P => by
    unfold combineAcc
    split
    · rename_i h
      have h2 := (beqL_iff _ _).1 h
      rw [peval_combineAcc x _ P, peval, ← h2]
      push_cast
      ring
    · rw [peval, peval_combineAcc x t P, peval]

theorem peval_filter_ne_zero (x : ℕ → ℝ) : ∀ P : Poly,
    peval x (P.filter (fun u => !decide (u.1 = 0))) = peval x P
  | [] => rfl
  | t :: P => by
    by_cases h : t.1 = 0
    · simp [List.filter, h, peval, peval_filter_ne_zero x P]
    · simp [List.filter, h, peval, peval_filter_ne_zero x P]

/-- The normal form: sorted, equal exponents merged, zero coefficients dropped. -/
def normP (P : Poly) : Poly :=
  match msortF P.length P with
  | [] => []
  | t :: R => (combineAcc t R).filter (fun u => !decide (u.1 = 0))

theorem peval_normP (x : ℕ → ℝ) (P : Poly) : peval x (normP P) = peval x P := by
  have hp := peval_perm (msortF_perm P.length P) x
  unfold normP
  split
  · rename_i h
    rw [h] at hp
    rw [← hp]
  · rename_i t R h
    rw [h] at hp
    rw [peval_filter_ne_zero, peval_combineAcc, ← hp, peval]

/-- Exact equality of term lists, with `beqL` on the exponents. -/
def beqPoly : Poly → Poly → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | s :: P, t :: R => decide (s.1 = t.1) && beqL s.2 t.2 && beqPoly P R

theorem eq_of_beqPoly : ∀ P R : Poly, beqPoly P R = true → P = R
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [beqPoly] at h
  | _ :: _, [], h => by simp [beqPoly] at h
  | s :: P, t :: R, h => by
    simp only [beqPoly, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [eq_of_beqPoly P R h3, Prod.ext h1 ((beqL_iff _ _).1 h2)]

/-- Polynomial identity by normal forms. -/
def polyEqN (P R : Poly) : Bool := beqPoly (normP P) (normP R)

/-- If `polyEqN P R` accepts (equal normal forms), `P` and `R` take the same value at every point. -/
theorem polyEqN_sound {P R : Poly} (h : polyEqN P R = true) (x : ℕ → ℝ) :
    peval x P = peval x R := by
  rw [← peval_normP x P, ← peval_normP x R, eq_of_beqPoly _ _ h]

/-- The terms `Q i j * z_i * z_j` for `j < m`. -/
def gramRow (Q : List (List ℚ)) (z : List (List ℕ)) (i : ℕ) : ℕ → Poly
  | 0 => []
  | j + 1 => (ent Q i j, addE (z.getD i []) (z.getD j [])) :: gramRow Q z i j

/-- The terms `Q i j * z_i * z_j` for `i < m`, `j < N`. -/
def gramAux (Q : List (List ℚ)) (z : List (List ℕ)) (N : ℕ) : ℕ → Poly
  | 0 => []
  | i + 1 => gramRow Q z i N ++ gramAux Q z N i

/-- `zᵀ Q z` as a list of `N²` terms, `N = z.length`. -/
def gram (Q : List (List ℚ)) (z : List (List ℕ)) : Poly := gramAux Q z z.length z.length

theorem peval_gramRow (x : ℕ → ℝ) (Q : List (List ℚ)) (z : List (List ℕ)) (i : ℕ) :
    ∀ m, peval x (gramRow Q z i m) =
      ∑ j ∈ range m, mono x (z.getD i []) * (ent Q i j : ℝ) * mono x (z.getD j [])
  | 0 => by simp [gramRow, peval]
  | m + 1 => by
    rw [gramRow, peval, peval_gramRow x Q z i m, Finset.sum_range_succ, mono_addE]
    ring

theorem peval_gramAux (x : ℕ → ℝ) (Q : List (List ℚ)) (z : List (List ℕ)) (N : ℕ) :
    ∀ m, peval x (gramAux Q z N m) = ∑ i ∈ range m, ∑ j ∈ range N,
      mono x (z.getD i []) * (ent Q i j : ℝ) * mono x (z.getD j [])
  | 0 => by simp [gramAux, peval]
  | m + 1 => by
    rw [gramAux, peval_append, peval_gramRow, peval_gramAux x Q z N m, Finset.sum_range_succ]
    ring

/-- `c * x^e * R`. -/
def scaleShift (c : ℚ) (e : List ℕ) : Poly → Poly
  | [] => []
  | t :: P => (c * t.1, addE e t.2) :: scaleShift c e P

theorem peval_scaleShift (x : ℕ → ℝ) (c : ℚ) (e : List ℕ) :
    ∀ P, peval x (scaleShift c e P) = (c : ℝ) * mono x e * peval x P
  | [] => by simp [scaleShift, peval]
  | t :: P => by
    rw [scaleShift, peval, peval, peval_scaleShift x c e P, mono_addE]
    push_cast
    ring

/-- The product of two polynomials (all pairwise products of terms, unmerged). -/
def pmul : Poly → Poly → Poly
  | [], _ => []
  | s :: P, R => scaleShift s.1 s.2 R ++ pmul P R

theorem peval_pmul (x : ℕ → ℝ) : ∀ P R, peval x (pmul P R) = peval x P * peval x R
  | [], R => by simp [pmul, peval]
  | s :: P, R => by
    rw [pmul, peval_append, peval_scaleShift, peval_pmul x P R, peval]
    ring

/-! ## 4. Sum-of-squares and Positivstellensatz certificates -/

/-- One block `g · zᵀ Q z` of a certificate, with `Q = L · diag d · Lᵀ` (or, when `d = []`,
`Q = L Lᵀ + E` with `E` diagonally dominant, `checkCholDDZ`). -/
structure Block where
  g : Poly
  z : List (List ℕ)
  Q : List (List ℚ)
  L : List (List ℚ)
  d : List ℚ

/-- The block's polynomial `g · zᵀ Q z`. -/
def Block.poly (b : Block) : Poly := pmul b.g (gram b.Q b.z)

/-- The block's Gram matrix passes the LDLᵀ check, or, when `d = []`, `L` holds an approximate
Cholesky factor `R` and the Gram matrix passes `checkCholDDZ`. -/
def Block.ok (b : Block) : Bool :=
  match b.d with
  | [] => checkCholDDZ b.z.length b.Q b.L
  | _ :: _ => checkLDL b.z.length b.Q b.L b.d

/-- `∑ g_b · σ_b` as one list of terms. -/
def blocksPoly : List Block → Poly
  | [] => []
  | b :: bs => b.poly ++ blocksPoly bs

/-- `∑ λ_j · h_j` as one list of terms, from the pairs `(λ_j, h_j)`. -/
def eqsPoly : List (Poly × Poly) → Poly
  | [] => []
  | m :: eqs => pmul m.1 m.2 ++ eqsPoly eqs

/-- `∑ g_b · σ_b + ∑ λ_j · h_j`. (Two structural recursions: the kernel does not unfold
well-founded recursion, so a single function recursing on both lists would get stuck.) -/
def certPoly (bs : List Block) (eqs : List (Poly × Poly)) : Poly := blocksPoly bs ++ eqsPoly eqs

/-- The Positivstellensatz check: `p = ∑ g_b σ_b + ∑ λ_j h_j` coefficient by coefficient on the
support `S`, and every Gram matrix is PSD by LDLᵀ. -/
def checkPsatz (p : Poly) (bs : List Block) (eqs : List (Poly × Poly)) (S : List (List ℕ)) :
    Bool :=
  bs.all Block.ok && polyEq S p (certPoly bs eqs)

/-- A block whose Gram matrix passes its check gives a nonnegative `zᵀ Q z` at every point. -/
theorem Block.sigma_nonneg {b : Block} (h : b.ok = true) (x : ℕ → ℝ) :
    0 ≤ peval x (gram b.Q b.z) := by
  rw [gram, peval_gramAux]
  unfold Block.ok at h
  split at h
  · exact cholDDZ_quad_nonneg h (fun i => mono x (b.z.getD i []))
  · exact quad_nonneg h (range b.z.length) (fun a => a) (fun a ha => Finset.mem_range.1 ha)
      (fun i => mono x (b.z.getD i []))

theorem blocksPoly_nonneg (x : ℕ → ℝ) : ∀ (bs : List Block),
    (∀ b ∈ bs, b.ok = true) → (∀ b ∈ bs, 0 ≤ peval x b.g) → 0 ≤ peval x (blocksPoly bs)
  | [], _, _ => by simp [blocksPoly, peval]
  | b :: bs, hok, hg => by
    rw [blocksPoly, peval_append, Block.poly, peval_pmul]
    have h1 := Block.sigma_nonneg (hok b (by simp)) x
    have h2 := blocksPoly_nonneg x bs (fun b' hb' => hok b' (by simp [hb']))
      (fun b' hb' => hg b' (by simp [hb']))
    have h3 := hg b (by simp)
    exact add_nonneg (mul_nonneg h3 h1) h2

theorem eqsPoly_zero (x : ℕ → ℝ) : ∀ (eqs : List (Poly × Poly)),
    (∀ m ∈ eqs, peval x m.2 = 0) → peval x (eqsPoly eqs) = 0
  | [], _ => by simp [eqsPoly, peval]
  | m :: eqs, hh => by
    rw [eqsPoly, peval_append, peval_pmul, hh m (by simp), mul_zero, zero_add]
    exact eqsPoly_zero x eqs (fun m' hm' => hh m' (by simp [hm']))

theorem certPoly_nonneg (x : ℕ → ℝ) (bs : List Block) (eqs : List (Poly × Poly))
    (hok : ∀ b ∈ bs, b.ok = true) (hg : ∀ b ∈ bs, 0 ≤ peval x b.g)
    (hh : ∀ m ∈ eqs, peval x m.2 = 0) : 0 ≤ peval x (certPoly bs eqs) := by
  rw [certPoly, peval_append, eqsPoly_zero x eqs hh, add_zero]
  exact blocksPoly_nonneg x bs hok hg

/-- Soundness of `checkPsatz`: `p x ≥ 0` wherever every `g_b x ≥ 0` and every `h_j x = 0`. -/
theorem checkPsatz_sound {p : Poly} {bs : List Block} {eqs : List (Poly × Poly)}
    {S : List (List ℕ)} (h : checkPsatz p bs eqs S = true) (x : ℕ → ℝ)
    (hg : ∀ b ∈ bs, 0 ≤ peval x b.g) (hh : ∀ m ∈ eqs, peval x m.2 = 0) : 0 ≤ peval x p := by
  simp only [checkPsatz, Bool.and_eq_true, List.all_eq_true] at h
  rw [polyEq_sound h.2 x]
  exact certPoly_nonneg x bs eqs h.1 hg hh

/-- The Positivstellensatz check with the identity by normal forms (`polyEqN`; no support list).
Usually much faster than `checkPsatz` for certificates with many terms. -/
def checkPsatzN (p : Poly) (bs : List Block) (eqs : List (Poly × Poly)) : Bool :=
  bs.all Block.ok && polyEqN p (certPoly bs eqs)

/-- Soundness of `checkPsatzN`. -/
theorem checkPsatzN_sound {p : Poly} {bs : List Block} {eqs : List (Poly × Poly)}
    (h : checkPsatzN p bs eqs = true) (x : ℕ → ℝ)
    (hg : ∀ b ∈ bs, 0 ≤ peval x b.g) (hh : ∀ m ∈ eqs, peval x m.2 = 0) : 0 ≤ peval x p := by
  simp only [checkPsatzN, Bool.and_eq_true, List.all_eq_true] at h
  rw [polyEqN_sound h.2 x]
  exact certPoly_nonneg x bs eqs h.1 hg hh

/-- Plain SOS: `p = zᵀ Q z` with `Q = L · diag d · Lᵀ`, `d ≥ 0`. -/
def checkSOS (p : Poly) (z : List (List ℕ)) (Q L : List (List ℚ)) (d : List ℚ)
    (S : List (List ℕ)) : Bool :=
  checkPsatz p [⟨[(1, [])], z, Q, L, d⟩] [] S

/-- Soundness of `checkSOS`: `p ≥ 0` on all of ℝⁿ. -/
theorem checkSOS_sound {p : Poly} {z : List (List ℕ)} {Q L : List (List ℚ)} {d : List ℚ}
    {S : List (List ℕ)} (h : checkSOS p z Q L d S = true) (x : ℕ → ℝ) : 0 ≤ peval x p :=
  checkPsatz_sound h x (by simp [peval, mono, monoAt]) (by simp)

/-! ## 5. Lovász theta -/

/-- `M` is PSD on `range n`: exact LDLᵀ, or, when `d = []`, `L` is a Cholesky factor (`checkCholDDZ`). -/
def psdOK (n : ℕ) (M L : List (List ℚ)) (d : List ℚ) : Bool :=
  match d with
  | [] => checkCholDDZ n M L
  | _ :: _ => checkLDL n M L d

/-- `psdOK` gives a positive semidefinite quadratic form on `range n`. -/
theorem psdOK_quad_nonneg {n : ℕ} {M L : List (List ℚ)} {d : List ℚ} (h : psdOK n M L d = true)
    (v : ℕ → ℝ) : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * (ent M i j : ℝ) * v j := by
  unfold psdOK at h
  split at h
  · exact cholDDZ_quad_nonneg h v
  · exact quad_nonneg h (range n) (fun a => a) (fun a ha => Finset.mem_range.1 ha) v

/-- A Lovász theta dual certificate for the graph `adj` on `0, …, n - 1`: `M` is PSD (`psdOK`),
`M a a = t - 1`, and `M a b = -1` for distinct non-adjacent `a, b` (that is, `M = t I - A` with
`A_ab = 1` off the edges). -/
def checkTheta (n : ℕ) (M L : List (List ℚ)) (d : List ℚ) (t : ℚ) (adj : ℕ → ℕ → Bool) : Bool :=
  psdOK n M L d && decide (0 ≤ t) &&
    allBelow (fun a => decide (ent M a a = t - 1) &&
      allBelow (fun b => decide (a = b) || adj a b || decide (ent M a b = -1)) n) n

/-- Soundness of `checkTheta`: every independent set has at most `t` elements. -/
theorem theta_bound {n : ℕ} {M L : List (List ℚ)} {d : List ℚ} {t : ℚ} {adj : ℕ → ℕ → Bool}
    (h : checkTheta n M L d t adj = true) (S : Finset ℕ) (hS : ∀ a ∈ S, a < n)
    (hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = false) : (S.card : ℚ) ≤ t := by
  simp only [checkTheta, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, ht0⟩, hent⟩ := h
  have hent' := (allBelow_iff _ _).1 hent
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hent'
  have hdiag : ∀ a ∈ S, ent M a a = t - 1 := fun a ha => (hent' a (hS a ha)).1
  have hoff : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ent M a b = -1 := by
    intro a ha b hb hab
    have := (allBelow_iff _ _).1 (hent' a (hS a ha)).2 b (hS b hb)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hab, false_or, hind a ha b hb hab] at this
    simpa using this
  have hq : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (1 : ℝ) * (ent M a b : ℝ) * 1 := by
    have h0 := psdOK_quad_nonneg hc (fun i => if i ∈ S then (1 : ℝ) else 0)
    have hsub : range n ∩ S = S :=
      Finset.inter_eq_right.2 fun a ha => Finset.mem_range.2 (hS a ha)
    have e : ∑ i ∈ range n, ∑ j ∈ range n, (if i ∈ S then (1 : ℝ) else 0) * (ent M i j : ℝ) *
        (if j ∈ S then (1 : ℝ) else 0) = ∑ a ∈ S, ∑ b ∈ S, (1 : ℝ) * (ent M a b : ℝ) * 1 := by
      have e1 : ∀ i, ∑ j ∈ range n, (if i ∈ S then (1 : ℝ) else 0) * (ent M i j : ℝ) *
          (if j ∈ S then (1 : ℝ) else 0) =
            if i ∈ S then ∑ b ∈ S, (1 : ℝ) * (ent M i b : ℝ) * 1 else 0 := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hi, if_true, mul_ite, mul_zero]
          rw [Finset.sum_ite_mem, hsub]
        · simp [hi]
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_ite_mem, hsub]
    rw [← e]
    exact h0
  have hrow : ∀ a ∈ S, ∑ b ∈ S, (1 : ℝ) * (ent M a b : ℝ) * 1 = t - S.card := by
    intro a ha
    rw [← Finset.add_sum_erase S _ ha]
    have hrest : ∑ b ∈ S.erase a, (1 : ℝ) * (ent M a b : ℝ) * 1 = ∑ b ∈ S.erase a, (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hoff a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm]
      push_cast
      ring
    have h1 : 1 ≤ S.card := Finset.card_pos.2 ⟨a, ha⟩
    rw [hrest, hdiag a ha, Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul,
      Nat.cast_sub h1]
    push_cast
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_const] at hq
  simp only [nsmul_eq_mul] at hq
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]
    exact_mod_cast ht0
  · have hpos' : (0 : ℝ) < S.card := by exact_mod_cast hpos
    have : (S.card : ℝ) ≤ t := by nlinarith
    exact_mod_cast this

end PSDCert
