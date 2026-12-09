import Mathlib

/-!
# CertCheck: large finite computations checked by the kernel

A template for proofs whose core is a big finite check: a table of signs, a witness for every case,
all triples of a point set. The kernel runs the check; nothing is evaluated natively. Import this module and
follow the worked examples in `CertCheck.Examples`.

The five rules.
1. Data: every number in one literal, a `List` of `ℕ`/`ℤ` tuples (`pts`, `sq2` in `CertCheck.Examples`).
   No strings, no `Finset`, no structures. Read entries with `List.getD`.
2. Checker: one `Bool` function. Every loop recurses structurally, on the list itself or on an
   explicit bound that serves as fuel (`allBelow`, `anyBelow`, `allHints`). Never `termination_by`:
   the kernel does not unfold well-founded recursion, so `decide +kernel` gets stuck. Inside the
   checker use `&&`, `||`, `==`, `!=` and `decide (a ≤ b)` on `ℕ`/`ℤ`; loop over `ℕ` and convert with
   `finOf`, rather than letting `decide` unfold `Fintype`/`Finset` instances.
3. Soundness: one lemma, proved once for every possible certificate, `check = true → property`.
   Unfold with `Bool.and_eq_true`, `decide_eq_true_eq`, `bne_iff_ne`, `beq_iff_eq` and `allBelow_iff`.
   The property may use any Mathlib notion; only the checker has to compute.
4. Run: prove `check = true` by `decide +kernel`. Plain `decide` evaluates the instance twice (once
   in the tactic, once in the kernel); `rfl` also evaluates twice (the defeq check, then the kernel).
5. Symmetry: check one representative per orbit and prove once that the property is invariant
   (`of_orbit_reps`). `forall_distinct_of_sorted` is the common case: sorted triples cover all
   ordered triples of distinct indices, 6 times fewer checks.

Cost model (Lean 4.33.1): the kernel has fast `Nat` arithmetic on literals; `Int` goes through
`Nat`. Budget about 10^6 to 10^7 simple steps per second, and watch memory, not time: kernel
evaluation can need gigabytes. Measure with `/usr/bin/time -l`.
-/

namespace CertCheck

/-! ## 1. Loops with explicit fuel -/

/-- `allBelow p n` is `p 0 && p 1 && … && p (n - 1)`, by structural recursion on the bound `n`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

/-- `allBelow p n` holds exactly when `p k = true` for every `k < n`. -/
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

/-- `anyBelow p n`: some `k < n` has `p k = true`. -/
def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => anyBelow p n || p n

/-- `anyBelow p n` holds exactly when `p k = true` for some `k < n`. -/
theorem anyBelow_iff (p : ℕ → Bool) (n : ℕ) : anyBelow p n = true ↔ ∃ k < n, p k = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, h⟩
      · have hk' : k = n := by omega
        rw [hk'] at h
        exact Or.inr h

/-- `allHints ok i hs` checks `ok i h₀ && ok (i + 1) h₁ && …` along the certificate list `hs`: the
certificate supplies one witness per case and the checker only verifies it, never searches. -/
def allHints {β : Type} (ok : ℕ → β → Bool) : ℕ → List β → Bool
  | _, [] => true
  | i, h :: hs => ok i h && allHints ok (i + 1) hs

/-- **Soundness of `allHints`.** If `allHints ok i hs` accepts, every case `k` with `i ≤ k < i + hs.length` has a
witness `h` with `ok k h = true`. -/
theorem allHints_sound {β : Type} (ok : ℕ → β → Bool) (hs : List β) :
    ∀ i, allHints ok i hs = true → ∀ k, i ≤ k → k < i + hs.length → ∃ h, ok k h = true := by
  induction hs with
  | nil =>
    intro i _ k h1 h2
    simp only [List.length_nil, Nat.add_zero] at h2
    omega
  | cons h hs ih =>
    intro i hc k h1 h2
    simp only [allHints, Bool.and_eq_true] at hc
    by_cases hk : k = i
    · refine ⟨h, ?_⟩
      rw [hk]
      exact hc.1
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hc.2 k (by omega) (by omega)

/-- An element of `Fin n` from a natural number, so that checkers can loop over `ℕ`. -/
def finOf (n : ℕ) [NeZero n] (a : ℕ) : Fin n :=
  ⟨a % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- `finOf n` recovers every `i : Fin n` from its value. -/
theorem finOf_val {n : ℕ} [NeZero n] (i : Fin n) : finOf n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- A statement about every `i : Fin n`, from a loop over `ℕ`. -/
theorem forall_fin_of_allBelow {n : ℕ} [NeZero n] {P : Fin n → Prop} (p : ℕ → Bool)
    (hp : ∀ k, p k = true → P (finOf n k)) (h : allBelow p n = true) (i : Fin n) : P i := by
  rw [← finOf_val i]
  exact hp _ ((allBelow_iff p n).1 h i.val i.isLt)

/-! ## 2. Symmetry reduction -/

/-- The generic step: a property preserved by every symmetry `act g`, and checked on one
representative per orbit (`R`), holds everywhere. -/
theorem of_orbit_reps {α G : Type*} (act : G → α → α) (P R : α → Prop)
    (hinv : ∀ g x, P x → P (act g x)) (hcover : ∀ x, ∃ g r, R r ∧ act g r = x)
    (hreps : ∀ r, R r → P r) (x : α) : P x := by
  obtain ⟨g, r, hr, rfl⟩ := hcover x
  exact hinv g r (hreps r hr)

/-- The six orderings of a triple. If `P` survives swapping the first two and the last two entries
(these generate all six permutations), the sorted triples `i < j < k` cover every orbit, so the
checker visits `n (n - 1) (n - 2) / 6` triples instead of `n (n - 1) (n - 2)`. -/
theorem forall_distinct_of_sorted {α : Type*} [LinearOrder α] (P : α → α → α → Prop)
    (h12 : ∀ i j k, P i j k → P j i k) (h23 : ∀ i j k, P i j k → P i k j)
    (hs : ∀ i j k, i < j → j < k → P i j k) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i j k := by
  intro i j k hij hik hjk
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact hs i j k h1 h3
  · exact h23 _ _ _ (hs i k j h2 h3)
  · exact (lt_asymm h2 (h1.trans h3)).elim
  · exact h23 _ _ _ (h12 _ _ _ (hs k i j h2 h1))
  · exact h12 _ _ _ (hs j i k h1 h2)
  · exact (lt_asymm h3 (h1.trans h2)).elim
  · exact h12 _ _ _ (h23 _ _ _ (hs j k i h3 h2))
  · exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ (hs k j i h3 h1)))

end CertCheck
