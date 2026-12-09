# PSDCert reference

`PSDCert` turns exact rational certificates into real-valued theorems: positive semidefinite and positive definite
matrices, polynomial inequalities (on ℝⁿ, on a set `{gᵢ ≥ 0, hⱼ = 0}`, on a box) and Lovász theta bounds on
independent sets. A certificate is rational data in list literals; one `Bool` checker per certificate kind runs in the
kernel (`decide +kernel`), and one soundness theorem per kind, proved once, turns `check = true` into the statement.
The data come from the untrusted Python pipeline in [`tools/sos/`](../../tools/sos) (an SDP solve, rounding, exact
projection, facial reduction, exact LDLᵀ or a dyadic Cholesky factor).

The module `PSDCert.Basic` (namespace `PSDCert`) imports only Mathlib.

```
matrices (lists of rows)  ─► checkLDL / checkLDLPD / checkCholDDZ ─► quad_nonneg, inner_nonneg, Matrix.PosSemidef/PosDef
polynomials (Poly)        ─► polyEqN (identity by normal forms) ─┐
Gram blocks (Block)       ─► Block.ok (one of the matrix checks) ─┴► checkPsatzN ─► checkPsatzN_sound: 0 ≤ p x
theta data                ─► psdOK + the entry pattern of t·I − A ─► checkTheta ─► theta_bound: |S| ≤ t
```

## Matrices

A matrix is a `List (List ℚ)` of rows; `ent A i j` is its entry (`0` outside the lists).

| Declaration | What it is |
|---|---|
| `checkLDL n Q L d` | `d ≥ 0` and `Q i j = ∑ₖ L i k · d k · L j k` for all `i, j < n` (`L` need not be square or triangular) |
| `quad_nonneg` | from `checkLDL`: `0 ≤ ∑ v a · Q_ab · v b` over any finset of indices below `n` |
| `inner_nonneg` | from `checkLDL`: `0 ≤ ∑ Q_ab ⟪u a, u b⟫` for vectors `u a` in any real inner product space (the Gram form that performance-estimation proofs need) |
| `toMat n Q`, **`posSemidef_of_checkLDL`** | the real `n × n` matrix, and `checkLDL` gives Mathlib's `Matrix.PosSemidef` |
| `checkLDLPD n Q L d`, **`posDef_of_checkLDLPD`** | unit lower-triangular `L` and `n` pivots `> 0`: `Matrix.PosDef` |
| `checkCholDD n Q R`, `checkCholDDZ n Q R` | `Q` symmetric and `E = Q − R Rᵀ` diagonally dominant (`∑_{j ≠ i} |E i j| ≤ E i i`); `checkCholDDZ` is the same check in integer arithmetic (rescaled by common denominators), several times faster |
| `cholDDZ_quad_nonneg`, **`posSemidef_of_checkCholDDZ`**, `posSemidef_of_checkCholDD` | PSD from the Cholesky checks |
| `dd_quad_nonneg`, `quad_nonneg_of_dd` | a symmetric diagonally dominant matrix with nonnegative diagonal is PSD |
| `allBelow`, `sumBelow`, `dot2`, `dot3`, `dotZ`, `lcmDen`, `denOK`, `zMat` | the loops and arithmetic the checkers use |

Exact LDLᵀ makes the numbers grow with the size of the matrix (pivots are ratios of leading minors); for positive
definite matrices above about 20 rows a dyadic Cholesky factor (`tools/sos/choldd.py`) is faster to check. Singular
matrices, as in tight inequalities, need exact LDLᵀ.

## Polynomials

| Declaration | What it is |
|---|---|
| `Poly` | a list of terms `(c, e)` with `c : ℚ`, meaning `c · x 0 ^ e₀ · x 1 ^ e₁ · …`; terms need not be merged or sorted, but every exponent list should have the same length |
| `peval x p`, `mono x e`, `monoAt` | the value at `x : ℕ → ℝ` |
| `polyEqN P R`, `polyEqN_sound` | polynomial identity by normal forms (sort, merge, drop zeros): `peval x P = peval x R` |
| `polyEq S P R`, `polyEq_sound` | the same, coefficient by coefficient over a support list `S` |
| `normP`, `msortF`, `mergeF`, `combineAcc`, `beqL`, `leL`, `coeff` | normal forms and their parts |
| `gram Q z`, `pmul`, `scaleShift` | `zᵀ Q z` for a list of monomials `z`, products of polynomials |

## Sum-of-squares and Positivstellensatz certificates

| Declaration | What it is |
|---|---|
| `Block` (`g`, `z`, `Q`, `L`, `d`) | one term `g · zᵀ Q z` of a certificate, with `Q = L · diag d · Lᵀ`, or, when `d = []`, `Q = L Lᵀ + E` with `E` diagonally dominant |
| `Block.ok`, `Block.poly`, `Block.sigma_nonneg` | the block's Gram matrix passes its check, so `zᵀ Q z ≥ 0` |
| `blocksPoly`, `eqsPoly`, `certPoly bs eqs` | `∑ g_b σ_b + ∑ λ_j h_j` as one list of terms |
| `checkPsatzN p bs eqs`, **`checkPsatzN_sound`** | every block passes and `p = ∑ g_b σ_b + ∑ λ_j h_j` by normal forms; then `0 ≤ p x` wherever every `g_b x ≥ 0` and every `h_j x = 0` |
| `checkPsatz p bs eqs S`, `checkPsatz_sound` | the same with the identity over a support list `S` |
| `checkSOS p z Q L d S`, `checkSOS_sound` | the one-block case: `0 ≤ p x` on all of ℝⁿ |

## Lovász theta

| Declaration | What it is |
|---|---|
| `psdOK n M L d`, `psdOK_quad_nonneg` | `M` is PSD by exact LDLᵀ, or, when `d = []`, by a Cholesky factor `L` |
| `checkTheta n M L d t adj` | `M` is PSD, `M a a = t − 1`, and `M a b = −1` for distinct non-adjacent `a, b` (that is, `M = t I − A` for a matrix `A` that is 1 off the edges) |
| **`theta_bound`** | then every independent set of the graph `adj` on `0 … n − 1` has at most `t` vertices |

## Using a certificate: the bridge to the statement

`tools/sos/emit_lean.py` writes a module with the data (`cP`, `cBlocks`, `cEqs`), the kernel run
`theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel` and the theorem `cert_nonneg`, whose proof
instantiates the variables with `x := fun i => [a, b, c].getD i 0`, rewrites `peval` with
`simp [peval, mono, monoAt, cP]` and `ring`, and closes the side goals `0 ≤ peval x g` with `positivity` (and
`h = 0` with `linarith`). Write every rational literal with an ascription, `(-5/3 : ℚ)`: thousands of bare numerals
stay pending until the end of a definition and can time out. Neither `decide` nor `rfl` works for the kernel runs,
because ℚ arithmetic is irreducible for the elaborator.

## Examples

| Module | Headline theorem |
|---|---|
| `PSDCert.Examples.Quartic` | `cert_nonneg`: `0 ≤ 2x⁴ + 2x³y − x²y² + 5y⁴` (Parrilo's example) |
| `PSDCert.Examples.AmGm2` | `cert_nonneg`: `x⁴ + y⁴ + 2 − 4xy ≥ 0` |
| `PSDCert.Examples.AmGm4` | `cert_nonneg`: `x⁴ + y⁴ + z⁴ + w⁴ − 4xyzw ≥ 0` |
| `PSDCert.Examples.AmGm3Orthant` | `cert_nonneg`: `a³ + b³ + c³ − 3abc ≥ 0` for `a, b, c ≥ 0` (a Positivstellensatz certificate) |
| `PSDCert.Examples.Schur` | `schur`: Schur's inequality (t = 1), from a certificate for `(a + b + c)` times the Schur form |
| `PSDCert.Examples.Motzkin` | `motzkin`: `x⁴y² + x²y⁴ + 8 − 6x²y² ≥ 0`, a Motzkin-type polynomial that is not itself a sum of squares (the certificate is for `(x² + y² + 2)` times it; singular Gram matrix, facial reduction) |
| `PSDCert.Examples.Bernstein` | `on_box`: `x² − xy + y² − x/2 + 1/5 ≥ 0` on the unit square |
| `PSDCert.Examples.ThetaC5` | `cycleGraph_five`: `α(C₅) ≤ 2` for Mathlib's `cycleGraph 5`, from `θ(C₅) ≤ 22361/10000` |
| `PSDCert.Examples.ThetaC5xC5` | `indep_card_le_five`: `α(C₅ ⊠ C₅) ≤ 5` (Lovász 1979), exact LDLᵀ |
| `PSDCert.Examples.ThetaC5xC5Chol` | the same with a dyadic Cholesky factor |
| `PSDCert.Examples.PepGradientDescent` | `gd_unit_two`: two gradient steps on a 1-smooth convex function give `f(x₂) − f(x*) ≤ ‖x₀ − x*‖²/10` (Drori and Teboulle's rate), the PSD part checked by the kernel |

The specifications and certificates of these examples are in
[`tools/sos/examples/`](../../tools/sos/examples).
