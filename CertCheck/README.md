# CertCheck: large finite computations checked by the kernel

A template for proofs whose core is a big finite check: a table of signs, a witness for every case, all triples of a
point set. The kernel runs the check once; nothing is evaluated natively.

| Name | What it is |
|---|---|
| `allBelow p n`, `allBelow_iff` | `p 0 && … && p (n - 1)` by structural recursion on the bound, and its meaning |
| `anyBelow p n`, `anyBelow_iff` | some `k < n` has `p k = true` |
| `allHints ok i hs`, `allHints_sound` | one witness per case, checked in order: the certificate supplies witnesses, the checker never searches |
| `finOf`, `forall_fin_of_allBelow` | loop over `ℕ` and conclude a statement about every `i : Fin n` |
| `of_orbit_reps` | a property preserved by every symmetry and checked on one representative per orbit holds everywhere |
| `forall_distinct_of_sorted` | sorted triples cover all ordered triples of distinct indices (6 times fewer checks) |

## The five rules

1. **Data**: every number in one literal, a `List` of `ℕ`/`ℤ` tuples, read with `List.getD`.
2. **Checker**: one `Bool` function whose loops recurse structurally, on the list or on an explicit bound used as
   fuel. No `termination_by`: the kernel does not unfold well-founded recursion. Loop over `ℕ` and convert with
   `finOf`, so `Fin`/`Finset`/`Fintype` decision instances stay out of the checker.
3. **Soundness**: one lemma `check = true → property`, proved once for every certificate.
4. **Run**: `decide +kernel` on `check = true`. Plain `decide` and `rfl` evaluate twice.
5. **Symmetry**: check one representative per orbit (`of_orbit_reps`, `forall_distinct_of_sorted`).

`CertCheck.Examples` follows all five: no three of the 31 points `(x, x² mod 31)` are collinear (4,495 sorted triples
stand for 26,970 ordered ones), and every residue mod 101 is a sum of two squares (one witness per residue).

## Cost model

The kernel has fast `Nat` arithmetic on literals; `Int` goes through `Nat`. Budget about 10⁶ to 10⁷ simple steps per
second, and watch memory as well as time. When a `decide` or kernel type check takes more than about a second, switch
to `decide +kernel`; if the kernel time stays large, or witnesses can replace a search, write a checker.

The full list of declarations, module by module, is in
[docs/reference/CertCheck.md](../docs/reference/CertCheck.md); worked examples are in [docs/examples.md](../docs/examples.md).
