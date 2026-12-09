# CspPoly: certificates for minor conditions on polymorphisms

Given a finite template, a CSP template `A` or a promise template `(A, B)`, and a minor condition `Σ` (height-one
identities such as Siggers, Olšák, cyclic, weak near-unanimity, Hagemann–Mitschke chains or Barto–Bulín–Krokhin–Opršal's
`Σ(A, I)`), CspPoly turns a solver's answer to "does `Pol(A, B)` satisfy `Σ`?" into a Lean 4 theorem either way:

* **no**: a CNF encoding plus an LRAT refutation, replayed by the Lean kernel (`decide +kernel`), gives
  `¬ ∃ f, IsPol T f ∧ ∀ q ∈ qs, q.Holds f` (one symbol, stated on `Fin` functions) or `¬ ∃ G, Solves T C G` (any number
  of symbols);
* **yes**: explicit operation tables, checked by the kernel, give `∃ f, IsPol T f ∧ …` or `∃ G, Solves T C G`.

The solver, the trimmer, cake_lpr and every Python script stay outside the trusted base. All theorems use only
`propext`, `Classical.choice` and `Quot.sound`.

## How the encoding works

One Boolean variable per (symbol `s`, input tuple `xs`, output `b`): `var = 1 + ((code xs · #symbols + s) · nB + b)`
with `code` little-endian in base `nA`. Every clause carries a **reason** that a Boolean test checks in the kernel:

| reason | clause | why every solution satisfies it |
|---|---|---|
| `alo s xs` | `s(xs)` takes some value | `s` is a total function into `{0, …, nB-1}` |
| `amo s xs b c` | not both `b` and `c` | functionality |
| `pol s ri rows bs` | the columns of `rows` are not all mapped onto `bs` | each row is in `R^A`, `bs ∉ R^B`, `s` is a polymorphism |
| `idn qi as b fwd` | one side of identity `qi` equals `b` ⇒ the other side does | the identity holds |

`not_solves`: if the CNF of **any** list of valid reasons is unsatisfiable, no solution exists. So a certificate only
contains the reasons of an UNSAT core: the kernel never builds the full CNF (3.06 million clauses for `C5 → K3`, 666
in the certificate). The canonical assignment `tau` reads a solution off as `var s xs b ↦ (s(xs) = b)`; injectivity of
`var` on valid tuples makes it consistent.

## The examples (all kernel-checked, standard axioms)

| Theorem | Statement | Known result | Full CNF | Core | Hints |
|---|---|---|---|---|---|
| `K3Siggers4.main` | no 4-ary polymorphism of `K3` with `s(a,r,e,a) ≈ s(r,a,r,e)` | Siggers (2010); in the form of Kearnes–Marković–McKenzie (2014) | 4,356 | 9 | 17 |
| `K3Siggers6.main` | no 6-ary Siggers polymorphism `s(x,y,x,z,y,z) ≈ s(y,x,z,x,z,y)` of `K3` | Barto–Bulín–Krokhin–Opršal (BBKO, J. ACM 2021), Def. 6.8 and the proof of Thm 6.9 | 143,028 | 9 | 17 |
| `K3K4Olsak.main` | no Olšák polymorphism `K3 → K4` | follows from BBKO Lemma 6.4 | 191,823 | 118 | 460 |
| `K3K5Olsak.main` | no Olšák polymorphism `K3 → K5` (hence PCSP(K3, K5) is NP-hard, BBKO Cor. 6.3) | BBKO Lemma 6.4 (k = 3) | 241,419 | 201 | 3,250 |
| `C5K3Olsak.main` | no Olšák polymorphism `C5 → K3` | BBKO Lemma 6.6 | 3,062,740 | 666 | 4,536 |
| `C202NotHM4.main` | `Pol(C₂^{0,2})` does not satisfy HM(4) | F. Starke, PhD thesis (arXiv 2402.16729), Ch. 7 | 14,716 | 70 | 100 |
| `C2ppHM4.main` | `Pol(C₂^{++})` satisfies HM(4) (explicit tables) | Starke, Ch. 7 ("verified by computer") | – | – | – |
| `C202NotSigmaC3.main` | `Pol(C₂^{0,2})` does not satisfy `Σ(C₂^{++}, C₃)` | easy by hand: `C₃` has no homomorphism to `C₂^{0,2}` | 557,784 | 84 | 151 |

`C202NotHM4` and `C2ppHM4` certify, on both sides, Starke's separating condition showing that `C₂^{++}` does not
pp-construct `C₂^{0,2}` (minion homomorphisms preserve minor conditions; Barto–Opršal–Pinsker 2018). These are
re-derivations of published results, not new mathematics; the credit belongs to the authors named. The digraphs
`C₂^{++}` and `C₂^{0,2}` are Starke's, with his vertices `a, b, 1, 2` numbered `0, 1, 2, 3`.

## Making a certificate

The pipeline needs CaDiCaL, lrat-trim and cake_lpr ([docs/usage.md](../docs/usage.md#external-tools) shows how to
build them):

```
python3 tools/csp/run_case.py k3k5_olsak --out scratch/k3k5    # cases are defined in tools/csp/cases.py
lake env lean scratch/k3k5/cert.lean
python3 tools/csp/conditions.py cond C2pp hm 4                  # a quick SAT check, with the model verified
python3 tools/csp/witness.py C2pp hm 4                          # operation tables for an existence proof
```

`run_case.py` writes the full CNF with the reason of every clause, solves it, extracts and re-solves an UNSAT core
(two rounds by default), checks the final core's trimmed proof with cake_lpr, and writes a Lean module with the core
reasons and the packed proof. A new case needs a Python template and condition in `cases.py` together with the
matching Lean definitions; the kernel checks only the Lean side, so a mismatch makes the check fail, not pass.

## Limits

* Arity: the number of `pol` clauses is `|R^A|^m · (|B|^r − |R^B|)`; 6-ary over a 16-edge digraph is already 335
  million clauses. Symmetry reduction (variables per orbit of the identities) is not implemented.
* The kernel replays about 1 ms and 0.2 MB per hint; certificates above about 30,000 hints need segments
  (`SatCert.GlueSeg`).
* Multi-symbol conditions are stated on lists (`Solves`); the `Fin` bridge covers one symbol.
* pp-constructability itself is not formalised: separations are stated as "satisfies Σ / does not satisfy Σ".

Prior art and credits are in the main [README](../README.md#prior-art-and-credit).
The full list of declarations, module by module, is in
[docs/reference/CspPoly.md](../docs/reference/CspPoly.md); worked examples are in [docs/examples.md](../docs/examples.md).
