# PSDCert: exact PSD, SOS and Positivstellensatz certificates checked by the kernel

Use it when a proof needs a polynomial inequality (on ℝⁿ, on `{gᵢ ≥ 0}`, on a box), a positive semidefinite or
positive definite matrix, a Lovász theta or other SDP dual bound, or the PSD part of a performance-estimation (PEP)
proof. A certificate is rational data in list literals; one `Bool` checker per certificate kind runs in the kernel
(`decide +kernel`), and one soundness theorem per kind, proved once, turns `check = true` into a statement about
real numbers. The data come from the Python pipeline in `tools/sos/` (an SDP solve, rounding, exact projection,
facial reduction, exact LDLᵀ or a dyadic Cholesky factor); nothing from the pipeline is trusted.

## Checkers and their soundness theorems

| Checker | Certificate | Soundness |
|---|---|---|
| `checkLDL n Q L d` | `Q = L · diag d · Lᵀ`, `d ≥ 0` | `quad_nonneg`, `inner_nonneg` (the Gram form in any real inner product space), `posSemidef_of_checkLDL` |
| `checkLDLPD n Q L d` | the same with unit lower-triangular `L` and `d > 0` | `posDef_of_checkLDLPD` |
| `checkCholDDZ n Q R` | `Q = R Rᵀ + E`, `R` dyadic, `E` diagonally dominant, in integer arithmetic | `posSemidef_of_checkCholDDZ` |
| `checkPsatzN p blocks eqs` | `p = ∑ g_b · z_bᵀ Q_b z_b + ∑ λ_j h_j`, compared by normal forms | `checkPsatzN_sound`: `0 ≤ p x` when every `0 ≤ g_b x` and every `h_j x = 0` |
| `checkSOS` | the one-block case | `checkSOS_sound`: `0 ≤ p x` on ℝⁿ |
| `checkTheta n M L d t adj` | a PSD `M` with `M_aa = t − 1` and `M_ab = −1` on non-adjacent pairs | `theta_bound`: every independent set has at most `t` vertices |

## Workflow

```
python3 tools/sos/sos.py SPEC.json -o CERT.json          # or psd.py for a matrix, bernstein.py for a box
python3 tools/sos/emit_lean.py CERT.json -o OUT.lean     # --psd, --theta ADJ, --route ring, --epilogue FILE
lake env lean OUT.lean
```

The pipeline needs Python 3.11 to 3.14 with numpy, scipy, sympy, python-flint and cvxpy with the Clarabel solver
(SCS as a fallback; see [docs/usage.md](../docs/usage.md#python-packages)). The specifications and certificates of the
examples are in `tools/sos/examples/`.

1. **Data**: a polynomial is a list of terms `(c, e)`, `c : ℚ`, meaning `c * x 0 ^ e₀ * x 1 ^ e₁ * …` (`peval`); every
   exponent list has the same length. Matrices are lists of rows. Write every rational literal with an ascription,
   `(-5/3 : ℚ)`: thousands of bare numerals stay pending until the end of a definition and can time out.
2. **Run** each checker with `decide +kernel` on `check = true`. Neither `decide` nor `rfl` works, because ℚ
   arithmetic is irreducible for the elaborator.
3. **Bridge** to the statement with `x := fun i => [a, b, c].getD i 0`: `simp [peval, mono, monoAt, cP]` then `ring`;
   the side goals `0 ≤ peval x g` close with `simp [peval, mono, monoAt]` then `positivity`.
4. **Kernel pitfalls**: a function that recurses on two arguments in turn is compiled by well-founded recursion and the
   kernel gets stuck (hence `blocksPoly` and `eqsPoly`); a check that evaluates to `false` reports the misleading
   `did not reduce to isTrue or isFalse`; `ℚ` arithmetic costs about 6 times `ℤ` arithmetic in the kernel.

## Choosing the route (measured)

- **Small identities.** Below a Gram size of about 20, `ring` plus `positivity` (`emit_lean.py --route ring`) is
  faster than the kernel route.
- **Larger ones.** Use the kernel route. A 25 × 25 theta matrix took 42.5 s by `ring` and 12.2 s by the kernel
  (10.3 s in Cholesky form); these are whole-file times from a setup in which each file also compiled the library.
- **Positive definite matrices above about 20 rows.** Prefer the dyadic Cholesky form (`tools/sos/choldd.py`
  converts a certificate): kernel time for n = 30 / 45 / 60 was 2.1 / 6.3 / 16.5 s, against 6.4 / 20.5 / 48.6 s for
  exact LDLᵀ, whose entries grow to hundreds of bits.
- **Singular Gram matrices** (tight inequalities) need exact LDLᵀ after facial reduction, which `sos.py` does.

## Examples

`PSDCert.Examples`: Parrilo's quartic, AM–GM in two and four variables and on the orthant, Schur's inequality, a
Motzkin-type form (facial reduction), a Bernstein certificate on the unit square, Lovász theta bounds for C₅ and
C₅ ⊠ C₅ (exact LDLᵀ and dyadic Cholesky), and two steps of gradient descent (a PEP certificate).

Prior art and credits are in the main [README](../README.md#prior-art-and-credit).
The full list of declarations, module by module, is in
[docs/reference/PSDCert.md](../docs/reference/PSDCert.md); worked examples are in [docs/examples.md](../docs/examples.md).
