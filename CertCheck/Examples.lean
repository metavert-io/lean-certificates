import CertCheck.Basic

/-!
# CertCheck.Examples: two worked examples

1. No three of 31 points `(x, x² mod 31)` are collinear: data, checker, soundness, kernel run and symmetry.
2. Every residue mod 101 is a sum of two squares: a certificate with one witness per case.
-/

namespace CertCheck.Examples

/-! ## 1. Worked example: no three of 31 lattice points are collinear

Data, checker, soundness, kernel run and symmetry together. The `C(31, 3) = 4495` sorted triples
stand for all `26970` ordered triples of distinct points. -/

/-- The data, one literal: the points `(x, x² mod 31)` for `x < 31` (on a conic mod 31). -/
def pts : List (ℤ × ℤ) :=
  [(0, 0), (1, 1), (2, 4), (3, 9), (4, 16), (5, 25), (6, 5), (7, 18), (8, 2), (9, 19), (10, 7),
    (11, 28), (12, 20), (13, 14), (14, 10), (15, 8), (16, 8), (17, 10), (18, 14), (19, 20),
    (20, 28), (21, 7), (22, 19), (23, 2), (24, 18), (25, 5), (26, 25), (27, 16), (28, 9), (29, 4),
    (30, 1)]

/-- Point `i` of the table. -/
def pt (i : ℕ) : ℤ × ℤ := pts.getD i (0, 0)

/-- Twice the signed area of the triangle `a b c`: zero exactly when the points are collinear. -/
def orient (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The checker: every sorted triple `i < j < k < 31` has nonzero orientation. -/
def check : Bool :=
  allBelow (fun k => allBelow (fun j => allBelow (fun i => orient (pt i) (pt j) (pt k) != 0) j) k) 31

theorem orient_swap12 (a b c : ℤ × ℤ) : orient b a c = - orient a b c := by
  unfold orient
  ring

theorem orient_swap23 (a b c : ℤ × ℤ) : orient a c b = - orient a b c := by
  unfold orient
  ring

/-- Soundness, proved once: if the checker accepts, no three distinct points are collinear. -/
theorem check_sound (h : check = true) : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    i < 31 → j < 31 → k < 31 → orient (pt i) (pt j) (pt k) ≠ 0 := by
  refine forall_distinct_of_sorted
    (fun i j k => i < 31 → j < 31 → k < 31 → orient (pt i) (pt j) (pt k) ≠ 0) ?_ ?_ ?_
  · intro i j k hP hj hi hk
    rw [orient_swap12, neg_ne_zero]
    exact hP hi hj hk
  · intro i j k hP hi hk hj
    rw [orient_swap23, neg_ne_zero]
    exact hP hi hj hk
  · intro i j k hij hjk _ _ hk
    have h1 := (allBelow_iff _ _).1 h k hk
    have h2 := (allBelow_iff _ _).1 h1 j hjk
    have h3 : (orient (pt i) (pt j) (pt k) != 0) = true := (allBelow_iff _ _).1 h2 i hij
    exact bne_iff_ne.1 h3

/-- The run: the kernel evaluates the checker once. -/
theorem check_ok : check = true := by decide +kernel

/-- **Example 1.** No three distinct points `(x, x² mod 31)`, `x < 31`, are collinear: every triangle they form
has nonzero (doubled) signed area. -/
theorem noThreeCollinear : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    i < 31 → j < 31 → k < 31 → orient (pt i) (pt j) (pt k) ≠ 0 :=
  check_sound check_ok

/-! ## 2. Worked example: a witness for every case

Every residue mod 101 is a sum of two squares. Searching would try up to `101²` pairs per residue;
the certificate gives one pair per residue and the checker only verifies it. -/

/-- The certificate, one literal: entry `r` is `(a, b)` with `a² + b² ≡ r (mod 101)`. -/
def sq2 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (1, 1), (2, 10), (0, 2), (0, 45), (0, 39), (1, 39), (2, 2), (0, 3), (1, 3),
    (4, 46), (4, 20), (0, 35), (0, 32), (1, 32), (0, 4), (0, 44), (1, 44), (0, 25), (0, 11),
    (0, 18), (0, 27), (0, 15), (0, 23), (0, 5), (1, 5), (2, 15), (2, 23), (2, 5), (0, 38), (0, 43),
    (1, 43), (0, 29), (1, 29), (2, 43), (0, 6), (0, 21), (1, 21), (3, 38), (2, 6), (2, 21), (3, 29),
    (0, 12), (1, 12), (0, 34), (1, 34), (0, 42), (1, 42), (0, 7), (1, 7), (2, 42), (0, 31), (1, 31),
    (0, 16), (1, 16), (0, 37), (1, 37), (0, 19), (1, 19), (2, 37), (3, 31), (2, 19), (3, 16), (0, 8),
    (0, 41), (1, 41), (3, 19), (0, 13), (1, 13), (0, 26), (0, 24), (1, 24), (3, 8), (2, 26), (2, 24),
    (0, 50), (0, 28), (0, 49), (0, 33), (0, 22), (0, 9), (0, 48), (1, 48), (0, 36), (0, 40), (1, 40),
    (0, 17), (0, 47), (1, 47), (3, 9), (2, 17), (0, 30), (1, 30), (3, 40), (0, 14), (0, 46), (0, 20),
    (1, 20), (2, 14), (0, 10)]

/-- The checker: the certificate has one entry per residue and each entry is a witness. -/
def checkSq : Bool :=
  (sq2.length == 101) && allHints (fun r w => (w.1 * w.1 + w.2 * w.2) % 101 == r) 0 sq2

/-- Soundness, proved once: if the checker accepts, every residue mod 101 is a sum of two squares. -/
theorem checkSq_sound (h : checkSq = true) : ∀ r < 101, ∃ a b : ℕ, (a ^ 2 + b ^ 2) % 101 = r := by
  simp only [checkSq, Bool.and_eq_true, beq_iff_eq] at h
  intro r hr
  obtain ⟨w, hw⟩ := allHints_sound _ sq2 0 h.2 r (Nat.zero_le r) (by rw [h.1]; omega)
  refine ⟨w.1, w.2, ?_⟩
  rw [sq, sq]
  exact beq_iff_eq.1 hw

/-- **Example 2.** Every residue modulo 101 is a sum of two squares of natural numbers. -/
theorem sumTwoSquares_mod101 : ∀ r < 101, ∃ a b : ℕ, (a ^ 2 + b ^ 2) % 101 = r :=
  checkSq_sound (by decide +kernel)

end CertCheck.Examples
