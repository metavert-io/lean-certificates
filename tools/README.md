# Tools: the untrusted side

Everything here runs outside Lean and is not trusted: the kernel re-checks whatever these scripts produce against
data that Lean generates itself, so a bug here can make a check fail but cannot make a false theorem pass.

## Requirements

- Python 3.9 or later (3.11 to 3.14 for `sos/`, whose CVXPY dependency ships binary packages for those versions).
- For SAT certificates: [CaDiCaL](https://github.com/arminbiere/cadical) (tested with 3.1.0, commit e4d9bd93),
  [lrat-trim](https://github.com/arminbiere/lrat-trim) (0.2.1-rc3, commit 4231949) and
  [cake_lpr](https://github.com/tanyongkiam/cake_lpr) (commit 033aad5), on your `PATH` or in the folder named by
  `$GRAPHCERT_SATBIN` / `$CSP_SATBIN`; the `python-sat` package for witness searches and the self-test.
- For `sat/symcheck_cnf.py`: nauty's `dreadnaut` (optional; it falls back to networkx for tiny inputs) and `networkx`.
- For `sos/`: numpy, scipy, sympy, python-flint and cvxpy with Clarabel (SCS as a fallback).

[docs/usage.md](../docs/usage.md#external-tools) shows how to install all of these, and
[docs/reference/tools.md](../docs/reference/tools.md) lists every command with its options.

## Contents

| Path | What it does |
|---|---|
| `sat/lrat2lean.py` | a trimmed LRAT proof as packed Lean data for `SatGlue.checkL` (or, with `--segments H`, for the segmented `checkSegL`/`checkFinL`); renames clause ids so the proof refers to the CNF's own clause numbers; rejects RAT steps |
| `sat/dimacs_strict.py` | a strict DIMACS reader (one header, no stray carriage returns, exact clause count), used by `lrat2lean.py` |
| `sat/satenc.py` | Python mirrors of the CNF generators in `SatCert/Encodings.lean`, clause for clause and in the same order; `--selftest` |
| `sat/symcheck_cnf.py` | symmetries of a tagged CNF (nauty), each re-verified, with lex-leader chains in the exact format of `SatEncodings.lexChains` and the proof obligations a Lean proof must discharge |
| `sat/examples/mk_paley17.py` | the CNF of `SatCert/Examples/Paley17.lean` |
| `sat/test/` | tests for `dimacs_strict.py` and `symcheck_cnf.py` |
| `graphcert/graphcert.py` | graphs, CNF mirrors of GraphCert's encoders, witness search, and the whole certificate pipeline (`certify`) |
| `graphcert/mkexamples.py`, `graphcert/templates/` | assemble `GraphCert/Examples/{Petersen,Grotzsch}.lean` from `data/graphcert` |
| `csp/cspenc.py` | the reason-tagged CNF encoding of "`Pol(A, B)` satisfies `Σ`", mirroring `CspPoly.Basic` |
| `csp/conditions.py` | digraph templates and named minor conditions; a quick SAT check with an independent model check |
| `csp/cases.py`, `csp/run_case.py` | the seven non-existence cases of the examples, and the pipeline that turns one case into a Lean certificate through an UNSAT core |
| `csp/witness.py` | operation tables for existence proofs (`checkTab`) |
| `sos/sos.py`, `sos/psd.py`, `sos/bernstein.py` | SOS/Positivstellensatz, PSD-matrix and Bernstein (box) certificates: an SDP solve, rounding, exact projection and facial reduction, exact LDLᵀ |
| `sos/choldd.py`, `sos/exact.py`, `sos/certcheck.py` | dyadic Cholesky conversion, exact rational helpers, an independent re-check with Python fractions |
| `sos/emit_lean.py` | a certificate as a Lean module importing `PSDCert.Basic` |
| `sos/examples/` | the specifications and certificates of the PSDCert examples, and generators for theta and PEP certificates |

Quick checks that need no solver:

```bash
python3 tools/sat/test/test_dimacs_strict.py
python3 tools/sat/satenc.py --selftest            # needs python-sat
python3 scripts/check_data.py                     # data/ agrees with the Lean files
```
