# CertCheck reference

`CertCheck` is a small template library for proofs whose core is a large finite check: a table of signs, a witness
for every case, all triples of a point set. The pattern has four parts: the data in one literal, one `Bool` checker,
one soundness lemma proved once for every certificate, and one kernel run (`decide +kernel`) of the checker on the
data. Nothing is evaluated natively. The other libraries follow the same pattern (`GraphCert.Witness`,
`CspPoly.checkTab`, `PSDCert`).

## CertCheck.Basic

Namespace `CertCheck`. Imports Mathlib.

### Loops with explicit fuel

| Declaration | What it is |
|---|---|
| `allBelow p n`, `allBelow_iff` | `p 0 && p 1 && … && p (n - 1)`, by structural recursion on the bound `n`; it is `true` exactly when `p k = true` for every `k < n` |
| `anyBelow p n`, `anyBelow_iff` | some `k < n` has `p k = true` |
| `allHints ok i hs`, `allHints_sound` | checks `ok i h₀ && ok (i + 1) h₁ && …` along a certificate list `hs`: the certificate supplies one witness per case, so the checker verifies and never searches; soundness gives a witness for every case `i ≤ k < i + hs.length` |
| `finOf n a`, `finOf_val` | an element of `Fin n` from a natural number, so that checkers loop over `ℕ` and avoid `Fin`/`Finset` decision instances |
| `forall_fin_of_allBelow` | a statement about every `i : Fin n` from a loop over `ℕ` |

### Symmetry reduction

| Declaration | What it is |
|---|---|
| `of_orbit_reps act P R …` | a property preserved by every symmetry `act g` and checked on one representative per orbit (`R`) holds everywhere |
| `forall_distinct_of_sorted P …` | if `P i j k` survives swapping the first two and the last two arguments, the sorted triples `i < j < k` cover every ordered triple of distinct entries (6 times fewer checks) |

### The five rules (from the module docstring)

1. **Data**: every number in one literal, a `List` of `ℕ`/`ℤ` tuples, read with `List.getD`. No strings, no
   `Finset`, no structures.
2. **Checker**: one `Bool` function whose loops recurse structurally, on the list or on an explicit bound used as
   fuel. Never `termination_by`: the kernel does not unfold well-founded recursion, so `decide +kernel` gets stuck.
   Use `&&`, `||`, `==`, `!=` and `decide (a ≤ b)` on `ℕ`/`ℤ`.
3. **Soundness**: one lemma, `check = true → property`, proved once. Unfold with `Bool.and_eq_true`,
   `decide_eq_true_eq`, `bne_iff_ne`, `beq_iff_eq` and `allBelow_iff`. The property may use any Mathlib notion.
4. **Run**: `decide +kernel` on `check = true`. Plain `decide` evaluates the instance twice (once in the tactic, once
   in the kernel), and so does `rfl`.
5. **Symmetry**: check one representative per orbit and prove once that the property is invariant.

**Cost model** (Lean 4.33.1). The kernel has fast `Nat` arithmetic on literals; `Int` goes through `Nat`. Budget
about 10⁶ to 10⁷ simple steps per second, and watch memory as well as time: kernel evaluation can need gigabytes.

## CertCheck.Examples

Namespace `CertCheck.Examples`. Two worked examples that follow all five rules.

| Declaration | What it states |
|---|---|
| `pts`, `pt i`, `orient a b c`, `check`, `check_sound`, `check_ok` | the data, the checker ("every sorted triple `i < j < k < 31` has nonzero orientation"), its soundness and its kernel run |
| **`noThreeCollinear`** | no three distinct points `(x, x² mod 31)`, `x < 31`, are collinear (4,495 sorted triples stand for 26,970 ordered ones) |
| `sq2`, `checkSq`, `checkSq_sound` | one witness `(a, b)` with `a² + b² ≡ r (mod 101)` for each residue `r`, and the checker |
| **`sumTwoSquares_mod101`** | every residue modulo 101 is a sum of two squares |

[docs/examples.md](../examples.md#1-a-finite-check-written-by-hand-certcheck) builds a new check of this kind from
scratch.
