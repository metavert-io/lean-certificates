# SatCert: SAT certificates as Lean theorems

`SatCert` turns an unsatisfiable CNF and an LRAT proof into a Lean theorem about mathematics, with the Lean kernel as
the only checker. It has three parts.

| Module | Gives |
|---|---|
| `SatCert.KernelLrat` | an LRAT (RUP) checker written with recursors and the kernel's GMP-accelerated `Nat` operations, with a soundness proof; variants for clauses produced by a Lean function (`checkG`, `checkI`) and for structured variable names (`checkR`, `checkRS`); packed proof data (`unpackC`). Imports only Lean's core library. |
| `SatCert.Encodings` (namespace `SatEncodings`) | CNF semantics (`litVal`, `ClauseSat`, `CnfSat`, `Unsat`), clauses with constants that mirror Python CNF builders (`build`), and encodings with an extension theorem each (the counters, reachability and bounded walks also with a completeness theorem): Sinz's sequential counter, pysat's sequential counter (clause for clause), a one-directional down counter, a totalizer, compatible families avoiding forbidden sets (`familyCNF`), lex-leader symmetry breaking (`exists_lexLeader`, `lexChains`, `symOK`), reachability and acyclicity, bounded walks, and order encodings. Bridge theorems: `card_lt_of_unsat` and its variants `_lex`, `_p`, `_d`. |
| `SatCert.Glue`, `SatCert.GlueSeg` (namespace `SatGlue`) | `checkL F steps = true → Unsat F` for a CNF `F` given as a Lean list (clause `j` keeps DIMACS number `j`), and the same for one proof split into segments (`checkSegL`, `checkFinL`) |

## The pipeline

```
encode in Lean (and mirror it in tools/sat/satenc.py) → CaDiCaL --lrat → lrat-trim → cake_lpr (a gate, not trusted)
→ tools/sat/lrat2lean.py → theorem cert : SatGlue.checkL F steps = true := by decide +kernel → a bridge theorem
```

The solver, the trimmer, cake_lpr and every script stay outside the trusted base: the kernel replays the proof
against the CNF that Lean generates itself. Clause order must match the DIMACS file, because LRAT names clauses by
position; the Python mirrors exist to make that easy. `SatCert/Examples/Paley17.lean` is the complete pattern:

```lean
def F : List (List ℕ) := familyCNF 17 4 compat []          -- "4 pairwise adjacent vertices of Paley(17)"
theorem cert : SatGlue.checkL F paleySteps = true := by decide +kernel
theorem unsat : Unsat F := SatGlue.checkL_sound F paleySteps cert
theorem cliqueFree4 : G.CliqueFree 4 := …                 -- from card_lt_of_unsat unsat …
```

`Paley17Sym.lean` adds lex-leader symmetry breaking (`tools/sat/symcheck_cnf.py` finds and verifies the symmetries;
Lean re-checks them with `symOK` and decodes with `card_lt_of_unsat_lex`), and `Paley17Seg.lean` replays the same
proof in three segments (`lrat2lean.py --segments H`). The data are in `data/sat/`.

## Costs (measured, Lean 4.33.1, Apple silicon)

About 1 ms of kernel time and 0.2 MB of memory per hint, on top of Mathlib's ~5.5 GB. Paley(17), 1,371 hints, is
checked inside a module that compiles in a few seconds. Keep one declaration below about 30,000 hints and segment
larger proofs. Only RUP proofs are accepted (CaDiCaL's `--lrat` output); proofs with RAT steps are rejected by
`lrat2lean.py`.

The full list of declarations, module by module, is in
[docs/reference/SatCert.md](../docs/reference/SatCert.md); worked examples are in [docs/examples.md](../docs/examples.md).
