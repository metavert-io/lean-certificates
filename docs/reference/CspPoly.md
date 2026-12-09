# CspPoly reference

`CspPoly` decides, with a certificate either way, whether the polymorphisms of a finite template satisfy a minor
condition. A template `(A, B)` has domains `{0, …, nA - 1}` and `{0, …, nB - 1}` and relations given by Boolean
membership tests on tuples written as lists (`A = B` gives an ordinary CSP template). A minor condition `Σ` has
function symbols with arities and identities `s(x_{l 0}, …) ≈ t(x_{r 0}, …)`.

- **No**: a CNF whose every clause carries a *reason* checked by a Boolean test, and an LRAT refutation replayed by
  the kernel. Any list of valid reasons may be used, so a certificate needs only the clauses of an UNSAT core.
- **Yes**: explicit operation tables, checked by the kernel.

The module `CspPoly.Basic` (namespace `CspPoly`) imports `SatCert.Glue`: it uses the CNF semantics of
`SatCert.Encodings` and the kernel replay `SatGlue.checkL`. The Python mirror of the encoding is
[`tools/csp/cspenc.py`](../../tools/csp/cspenc.py).

## 1. Tuples, codes and variables

| Declaration | What it is |
|---|---|
| `ValidT n r xs`, `validT n r xs`, `validT_iff` | `xs` is a tuple of length `r` over `{0, …, n - 1}` (and its Boolean test) |
| `code n xs`, `code_inj` | the base-`n` code of a tuple, little-endian |
| `var nA nB ns s xs b`, `var_inj` | the SAT variable "symbol `s` (of `ns`) maps the input tuple `xs` to `b`": `1 + ((code xs · ns + s) · nB + b)` |

## 2. Templates, conditions and their semantics

| Declaration | What it is |
|---|---|
| `Rel` (`arity`, `memA`, `memB`) | a relation symbol with its membership tests in `A` and in `B` |
| `Template` (`nA`, `nB`, `rels`) | a (promise) template |
| `Ident` (`nv`, `s`, `lhs`, `t`, `rhs`) | the identity `s(x_{lhs 0}, …) ≈ t(x_{rhs 0}, …)` in the variables `x_0 … x_{nv - 1}` |
| `Cond` (`ar`, `ids`), `Cond.arOf` | a minor condition: the arities of its symbols `0, 1, …` and its identities |
| `col`, `subst`, `image` | a column of rows, a tuple under an assignment, a symbol applied column by column |
| `Solves T C G` | `G : ℕ → List ℕ → ℕ` interprets every symbol of `C` by a polymorphism of `T` (fields `range`, `pol`) and the identities of `C` hold (`ident`) |

## 3. Reasons, clauses and soundness

| Declaration | What it is |
|---|---|
| `Reason` | the reason for one clause: `alo s xs` (`s(xs)` takes some value), `amo s xs b c` (not both `b` and `c`), `pol s ri rows bs` (the columns of `rows`, tuples of relation `ri` in `A`, are not mapped onto `bs`, which is not in relation `ri` of `B`), `idn qi as b fwd` (under the assignment `as`, one side of identity `qi` equal to `b` forces the other side) |
| `Reason.valid T C r` | the Boolean test that a reason is well formed and true of every solution |
| `Reason.clause T C r`, `V T C s xs b`, `dedupF` | the clause of a reason, the variable layout for `T` and `C` |
| `tau T C G`, `clause_sat` | the assignment read off a solution (`V s xs b` is true iff `G s xs = b`); every valid reason's clause holds under it |
| **`not_solves`** | if valid reasons give an unsatisfiable CNF, no `G` solves `C` over `T`: `¬ ∃ G, Solves T C G` |

## 4. Statements on `Fin` functions (one symbol)

| Declaration | What it is |
|---|---|
| `IsPol T f` | `f : (Fin m → Fin T.nA) → Fin T.nB` is a polymorphism of `T` |
| `Id1 m nv`, `Id1.Holds q f`, `Id1.toIdent`, `cond1 m nv qs` | a minor identity for one `m`-ary symbol, its meaning for `f`, and the one-symbol condition |
| `vals`, `liftL`, `solves_of_fin` | between `Fin` functions and the list-level `Solves` |
| **`no_pol_of_unsat`** | valid reasons with an unsatisfiable CNF: no `m`-ary polymorphism of `T` satisfies the identities `qs` |

## 5. Digraph templates and named identities

| Declaration | What it is |
|---|---|
| `digraph nA nB EA EB`, `isPol_digraph_iff` | the template of a pair of digraphs given by Boolean edge tests; its polymorphisms are the edge-preserving maps |
| `siggers4`, `siggers4_holds_iff` | Siggers, 4-ary: `s(a, r, e, a) ≈ s(r, a, r, e)` |
| `siggers6`, `siggers6_holds_iff` | Siggers, 6-ary: `s(x, y, x, z, y, z) ≈ s(y, x, z, x, z, y)` |
| `olsak`, `olsak_holds_iff` | Olšák: `o(x, x, y, y, y, x) ≈ o(x, y, x, y, x, y) ≈ o(y, x, x, x, y, y)` |
| `cyclic k`, `cyclic_holds_iff` | cyclic of arity `k + 1`: `c(x_0, …, x_k) ≈ c(x_1, …, x_k, x_0)` |
| `wnu k` | weak near-unanimity of arity `k` |
| `hm n` | the Hagemann–Mitschke chain of length `n` in height-one form (three-ary symbols `p₁ … pₙ`) |
| `sigmaAI nA EA nI EI` | the condition `Σ(A, I)` of Barto, Bulín, Krokhin and Opršal for digraphs `A` and `I` |

## 6. Existence by operation tables

| Declaration | What it is |
|---|---|
| `allLists L m`, `tabG tab nA s xs` | all lists of length `m` over `L`; the operations given by tables (row `s`, entry `code nA xs`) |
| `checkTab T C tab` | the Boolean check that the tables interpret every symbol by a polymorphism and satisfy every identity |
| **`solves_of_checkTab`**, `exists_solves_of_checkTab` | accepted tables solve the condition |
| `exists_pol_of_solves`, **`exists_pol_of_checkTab`** | the same on `Fin` functions, for one symbol: `∃ f, IsPol T f ∧ ∀ q ∈ qs, q.Holds f` |

## How a certificate module is laid out

Every example under `CspPoly/Examples/` that proves non-existence has the same shape (`tools/csp/run_case.py`
writes it):

```lean
def T : Template := digraph 3 3 (fun a b => decide (a ≠ b)) (fun a b => decide (a ≠ b))   -- the template
def C : Cond := cond1 4 3 [siggers4]                                                       -- the condition
def rs : List Reason := [.alo 0 [1, 2, 1, 0], …]                     -- the reasons of the UNSAT core
noncomputable def steps : List Nat := KernelLrat.unpackC 9 222 37 stepsD                 -- the LRAT proof
theorem rs_valid : rs.all (fun r => r.valid T C) = true := by decide +kernel
theorem rs_cert : SatGlue.checkL (rs.map (fun r => r.clause T C)) steps = true := by decide +kernel
theorem rs_unsat : SatEncodings.Unsat (rs.map (fun r => r.clause T C)) := SatGlue.checkL_sound _ steps rs_cert
theorem main : … := … no_pol_of_unsat T (by decide) [siggers4] rs rs_valid rs_unsat …    -- or not_solves
```

## Examples

| Theorem | Statement | Known result |
|---|---|---|
| `CspPoly.Examples.K3Siggers4.main` | no 4-ary polymorphism of `K3` satisfies `s(a,r,e,a) ≈ s(r,a,r,e)` | Siggers (2010), in the form of Kearnes, Marković and McKenzie (2014) |
| `CspPoly.Examples.K3Siggers6.main` | no 6-ary Siggers polymorphism of `K3` | Barto, Bulín, Krokhin and Opršal (J. ACM 2021) |
| `CspPoly.Examples.K3K4Olsak.main` | no Olšák polymorphism `K3 → K4` | follows from BBKO, Lemma 6.4 |
| `CspPoly.Examples.K3K5Olsak.main` | no Olšák polymorphism `K3 → K5` | BBKO, Lemma 6.4 |
| `CspPoly.Examples.C5K3Olsak.main` | no Olšák polymorphism `C5 → K3` | BBKO, Lemma 6.6 |
| `CspPoly.Examples.C202NotHM4.main` | `Pol(C₂^{0,2})` does not satisfy HM(4) | F. Starke, PhD thesis (arXiv:2402.16729), Ch. 7 |
| `CspPoly.Examples.C2ppHM4.main` | `Pol(C₂^{++})` satisfies HM(4) (explicit tables) | Starke, Ch. 7 |
| `CspPoly.Examples.C202NotSigmaC3.main` | `Pol(C₂^{0,2})` does not satisfy `Σ(C₂^{++}, C₃)` | easy by hand |

Sizes of the encodings and cores are in the [CspPoly README](../../CspPoly/README.md) and in
`data/csp/<case>/summary.json`.
