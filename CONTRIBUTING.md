# Contributing

Issues and pull requests are welcome: bug reports, questions, new certificates, new CNF encodings, better tools, and
corrections to the documentation or to the prior-art notes in the README. For a larger change, open an issue first so
that we can agree on the approach.

By contributing you agree that your contributions (code, Lean files, data and documentation alike) are licensed under
the MIT License ([`LICENSE`](LICENSE)), like everything else in the repository.

## Build and test

You need elan, git and about 7 GB of free memory per Lean process; the Python checks need Python 3.9 or later
(see [docs/usage.md](docs/usage.md) for the details and for the solvers).

```bash
lake exe cache get                     # Mathlib's compiled files
lake build                             # or: python3 scripts/build_sequential.py (one module at a time)
python3 scripts/check_axioms.py        # every headline theorem uses only propext, Classical.choice, Quot.sound
python3 scripts/check_data.py          # data/ and the Lean files agree (standard library only)
python3 tools/sat/test/test_dimacs_strict.py
python3 tools/sat/satenc.py --selftest # needs the python-sat package
```

These are the checks CI runs (`.github/workflows/build.yml`), together with "no declaration uses `sorry`" on the build
log and a compile of each standalone file in `data/graphcert/` (`lake env lean data/graphcert/Chvatal.lean`, …).
`python3 tools/sat/test/test_symcheck.py` tests the symmetry tool; it needs `networkx`, `python-sat` and CaDiCaL
(nauty's `dreadnaut` is used when installed).

## What a pull request should keep true

**Lean**

- No `sorry`, no new `axiom`, and nothing evaluated natively: no `native_decide`, `bv_decide` or
  `Lean.ofReduceBool`. Every theorem must depend on `propext`, `Classical.choice` and `Quot.sound` at most.
- Anything the kernel evaluates (`decide +kernel`) is a `Bool` function whose loops recurse structurally, on a list
  or on an explicit bound used as fuel; the kernel does not unfold well-founded recursion (no `termination_by`).
- A checker comes with one soundness theorem, proved for every input. A new CNF encoder comes with an extension
  theorem and a completeness theorem, and a bridge theorem from `Unsat` to the mathematical statement.
- Every file starts with a module docstring (`/-! … -/`), and every main definition and theorem has a docstring
  saying in words what it is or states. Add new headline theorems to `TARGETS` in `scripts/check_axioms.py`.
- Keep hand-written lines to about 120 characters (generated data literals may be longer) and follow the style of
  the surrounding file.
- Lean and Mathlib are pinned (v4.33.1). A version bump is a pull request of its own that updates `lean-toolchain`,
  `lakefile.toml` and `lake-manifest.json` together and rebuilds everything.

**Certificates and data**

- A new certificate is reproducible: its CNF, trimmed LRAT proof and cake_lpr verdict go to `data/` (or its
  specification and certificate JSON to `tools/sos/examples/`), the pipeline that produced it is in `tools/`, and
  `scripts/check_data.py` checks that the Lean file holds exactly that data.
- A Python mirror of a Lean encoder writes the same clauses in the same order as the Lean generator (LRAT names
  clauses by position). Test it against the Lean side on many inputs; the kernel only ever trusts the Lean side.
- Some example files are generated. `GraphCert/Examples/Petersen.lean` and `Grotzsch.lean` are assembled from the
  templates in `tools/graphcert/templates/` and the certificates in `data/graphcert/`: edit the templates and run
  `python3 tools/graphcert/mkexamples.py`. The certificate sections of nine `PSDCert/Examples/*.lean` files (the ones
  listed in `scripts/check_data.py`) are written by `tools/sos/emit_lean.py`. `scripts/check_data.py` fails if a
  generated part and its source disagree.

**Python**

- The tools stay outside the trusted base and say so; they must never run downloaded code. Prefer the standard
  library (the SOS tools are the exception: NumPy, SciPy, SymPy, python-flint, CVXPY).
- Each script starts with a docstring that shows its command line.

**Documentation**

- Update the library's README and [docs/reference/](docs/reference/README.md) when you add or change public
  declarations or tool options, and add a line to `CHANGELOG.md`.
- Credit prior work with a link; describe what is new only as far as you checked.
