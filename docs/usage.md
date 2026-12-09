# Usage guide

This guide covers installing and building the libraries, checking them, using them from your own Lean project,
making new certificates, and setting up the external tools. The [API reference](reference/README.md) lists what each
module provides, and the [worked examples](examples.md) walk through complete certificates.

- [Requirements](#requirements)
- [Installing](#installing)
- [Building](#building)
- [Checking](#checking)
- [Using the libraries from your own project](#using-the-libraries-from-your-own-project)
- [Making certificates](#making-certificates)
- [External tools](#external-tools)
- [Troubleshooting](#troubleshooting)

## Requirements

| For | You need |
|---|---|
| building and checking the Lean libraries | [elan](https://github.com/leanprover/elan), git, about 8 GB of disk, about 7 GB of free memory per Lean process |
| the checks in `scripts/` | Python 3.9 or later (standard library only) |
| making SAT, graph and CSP certificates | Python 3.9 or later with `python-sat`; CaDiCaL, lrat-trim and cake_lpr; nauty for symmetry breaking |
| making SOS, PSD and theta certificates | Python 3.11 to 3.14 with NumPy, SciPy, SymPy, python-flint, CVXPY, Clarabel and SCS |

Lean and Mathlib are pinned: `lean-toolchain` names Lean v4.33.1, `lakefile.toml` requires Mathlib v4.33.1, and
`lake-manifest.json` locks every dependency to a commit. Everything was tested on macOS on Apple silicon; the CI
workflow builds on Ubuntu.

## Installing

```bash
git clone https://github.com/metavert-io/lean-certificates
cd lean-certificates
lake exe cache get
```

The first `lake` command makes elan install Lean v4.33.1 if you do not have it. `lake exe cache get` clones Mathlib
and its dependencies into `.lake/packages/` and downloads Mathlib's compiled files (several GB) instead of building
Mathlib, which would take hours. Run it again whenever Lake reports that Mathlib needs to be rebuilt.

## Building

```bash
lake build                                  # all five libraries and every example
lake build GraphCert.Examples.Petersen      # one module and the modules it imports
python3 scripts/build_sequential.py         # every module, one at a time
```

Lake starts one Lean process per module and compiles independent modules at the same time. Each process needs 5.5
to 7 GB here (most of it is Mathlib), so a full parallel `lake build` can need several times that.
`scripts/build_sequential.py` runs `lake build +MODULE` for one module after another, in dependency order. On a 2026
Apple-silicon desktop, with the files on its internal SSD, the whole repository took 6 to 10 minutes this way.
Afterwards `lake build` has nothing left to do. `python3 scripts/build_sequential.py --list` prints the order without
building.

Keep the repository on a fast disk. Each `lake` command reads Mathlib's build records (tens of thousands of small
files) and each Lean process its compiled files (about 2 GB) before it starts on a module; on an external hard disk
that was busy with a backup, one module took longer than the whole build does on an SSD.

A library and its root module have the same name: `lake build CspPoly` builds the whole library, examples included,
while `lake build +CspPoly` builds only the module `CspPoly` (the file `CspPoly.lean`) and what it imports. Example
modules are not imported by the root modules; name them in full (`import CspPoly.Examples.C5K3Olsak`).

To check a Lean file of your own against the built libraries, put it anywhere in the repository and run
`lake env lean FILE.lean` (the folders `scratch/` and `work/` are ignored by git). In VS Code with the Lean 4
extension, open the repository folder; the editor uses the same toolchain and the compiled files from `lake build`.

## Checking

```bash
python3 scripts/check_axioms.py             # the axioms of the 65 headline theorems
python3 scripts/check_axioms.py GraphCert   # only the groups whose module name contains "GraphCert"
python3 scripts/check_data.py               # data/ agrees with the Lean files (no solver needed)
```

`check_axioms.py` runs `#print axioms` on each headline theorem (after `lake build`) and fails if any depends on
something beyond `propext`, `Classical.choice` and `Quot.sound`: `sorryAx`, a new `axiom`, or the axiom that
`native_decide` and `bv_decide` add for compiled evaluation would all show up. `check_data.py` regenerates every CNF
with the Python mirrors, converts every stored proof with `lrat2lean.py`, and checks that the Lean files hold exactly
that data; the kernel does not rely on this, it shows that the published data are the data behind the theorems.

To see the statement and axioms of a single theorem, save this as `scratch/Check.lean` (after `mkdir -p scratch`)
and run `lake env lean scratch/Check.lean`:

```lean
import CspPoly.Examples.C5K3Olsak

#check @CspPoly.Examples.C5K3Olsak.main
#print axioms CspPoly.Examples.C5K3Olsak.main
```

CI (`.github/workflows/build.yml`) runs the full build, a "no `sorry`" check on the build log, `check_axioms.py`,
a compile of each standalone certificate in `data/graphcert/`, `check_data.py` and the Python tests.

## Using the libraries from your own project

Your project must use Lean v4.33.1 (in its `lean-toolchain`: `leanprover/lean4:v4.33.1`) and Mathlib v4.33.1. With a
`lakefile.toml`:

```toml
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.33.1"

[[require]]
name = "lean_certificates"
git = "https://github.com/metavert-io/lean-certificates"
rev = "v1.0.0"
```

or, with a `lakefile.lean`:

```lean
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.33.1"
require lean_certificates from git "https://github.com/metavert-io/lean-certificates" @ "v1.0.0"
```

Then fetch the package, get Mathlib's compiled files and build:

```bash
lake update lean_certificates
lake exe cache get
lake build
```

Import what you need: `import SatCert`, `import GraphCert`, `import CspPoly.Basic`, `import PSDCert`,
`import CertCheck`. Lake compiles the modules of this package that your files import (the first time, a few minutes);
the five libraries depend only on Mathlib.

## Making certificates

Every certificate follows the same pattern: **data** in literals, a **checker** (a `Bool` function), its
**soundness** theorem (proved once in the library), a **kernel run** `theorem … : check data = true := by
decide +kernel`, and a **bridge** from the soundness theorem to the statement you want. What differs is where the
data come from.

| You want to prove | Use | Data from |
|---|---|---|
| a large finite statement (all cases of a table, all triples of a set) | `CertCheck` (`allBelow`, `allHints`, symmetry reduction) | your own checker; witnesses from any search |
| an exact chromatic, clique or independence number, no homomorphism, (no) perfect matching | `GraphCert` | `tools/graphcert/graphcert.py certify` (SAT), or witness tables alone |
| that a CNF you build in Lean is unsatisfiable, and what that means | `SatCert` (`SatEncodings` encoders, `SatGlue.checkL`) | your Python mirror of the encoder, CaDiCaL, lrat-trim, `tools/sat/lrat2lean.py` |
| that polymorphisms of a template do (not) satisfy a minor condition | `CspPoly` | `tools/csp/run_case.py` (no), `tools/csp/witness.py` (yes) |
| a polynomial inequality, a PSD or PD matrix, a theta bound | `PSDCert` | `tools/sos/sos.py`, `psd.py` or `bernstein.py`, then `emit_lean.py` |

The [worked examples](examples.md) do each of these from start to finish. Points that hold for all of them:

- **Clause order.** LRAT names clauses by position, so the DIMACS file the solver sees must list exactly the clauses
  the Lean generator produces, in the same order. The Python mirrors (`satenc.py`, `graphcert.py`, `cspenc.py`)
  exist for this; `check_data.py` shows how to test a mirror against the stored data. If the two disagree, the
  kernel check fails; it never passes wrongly.
- **Packed proofs.** `lrat2lean.py` packs the proof steps into hexadecimal literals that `KernelLrat.unpackC`
  unpacks inside the kernel. Keep a single `checkL` below about 30,000 hints and split larger proofs with
  `--segments` (one declaration per segment).
- **Only RUP steps.** CaDiCaL's `--lrat` proofs qualify; proofs with RAT, PR or SR steps are rejected.
- **Symmetry breaking.** `tools/sat/symcheck_cnf.py` finds symmetries of the clauses you mark as symmetric, verifies
  them and appends lex-leader chains; `SatEncodings.card_lt_of_unsat_lex` decodes the result, after Lean has
  re-checked each symmetry with `symOK` (see `SatCert/Examples/Paley17Sym.lean`). Lean regenerates the chains
  itself, so the tool is not trusted either.
- **Kernel runs.** Use `decide +kernel`, never `native_decide`. Large runs need `set_option maxHeartbeats 0 in` in
  front of the theorem, and large literals `set_option maxRecDepth 100000 in` in front of the definition, as in the
  examples.

## External tools

### Python packages

Use a virtual environment:

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install python-sat networkx
```

That is enough for `tools/sat`, `tools/graphcert` and `tools/csp` (`networkx` only for `symcheck_cnf.py` and its
tests). The SOS and PSD tools also need:

```bash
pip install numpy scipy sympy python-flint cvxpy clarabel scs
```

CVXPY publishes binary packages for Python 3.11 to 3.14 (December 2026). If `python3 --version` is newer, make the
environment with one of those versions instead and install both lists in it:

```bash
python3.14 -m venv --clear .venv
source .venv/bin/activate
pip install python-sat networkx
pip install numpy scipy sympy python-flint cvxpy clarabel scs
```

`--clear` empties an environment made earlier with the newer Python; without it, `python3` inside `.venv` stays the
newer version while `pip` installs for 3.14, and the SOS tools do not find their packages. The SOS tools were tested
with Python 3.12 and 3.14, CVXPY 1.9.4, Clarabel 0.11.1, python-flint 0.9.0, NumPy 2.5.5, SciPy 1.18.1 and SymPy
1.14.0; the other tools also with Python 3.15 and python-sat 1.9.dev26.

### SAT solver, proof trimmer, verified checker

The pipelines call three programs, found on your `PATH` (or in the folder named by `$GRAPHCERT_SATBIN` for
`graphcert.py` and by `$CSP_SATBIN` for the CSP tools). In a folder of your choice outside the repository:

```bash
git clone https://github.com/arminbiere/cadical && (cd cadical && ./configure && make)
git clone https://github.com/arminbiere/lrat-trim && (cd lrat-trim && ./configure && make)
git clone https://github.com/tanyongkiam/cake_lpr && (cd cake_lpr && make)
export PATH="$PWD/cadical/build:$PWD/lrat-trim:$PWD/cake_lpr:$PATH"
```

The commits tested are CaDiCaL e4d9bd93 (version 3.1.0), lrat-trim 4231949 (0.2.1-rc3) and cake_lpr 033aad5; the
three repositories were at these commits in December 2026. cake_lpr's `make` picks the x86-64 or ARMv8 build for your
machine. The `export` line lasts for the current terminal; to keep it, add it to your shell's startup file with `$PWD`
replaced by the full path of that folder.

- CaDiCaL writes the LRAT proof (`--lrat`). It is not trusted.
- lrat-trim removes the steps the refutation does not need. It exits with status 20 after a successful run (the
  SAT-solver convention), so the tools judge it by its output, not its exit status.
- cake_lpr is a formally verified checker (CakeML), used as an extra gate before Lean: the pipelines stop unless it
  prints the exact line `s VERIFIED UNSAT` (its exit status is 0 even when it rejects a proof). It needs about
  1.5 GB plus 40 times the proof's size in memory.

### nauty

`symcheck_cnf.py` uses nauty's `dreadnaut` to compute symmetries (it falls back to networkx for tiny inputs). Install
nauty with your package manager, for example `brew install nauty` on macOS or `sudo apt install nauty` on Debian
and Ubuntu.

### Environment variables

| Variable | Read by | Meaning |
|---|---|---|
| `GRAPHCERT_SATBIN` | `graphcert.py` | a folder holding `cadical`, `lrat-trim` and `cake_lpr` (default: your `PATH`) |
| `CSP_SATBIN` | `run_case.py`, `conditions.py`, `witness.py` | the same for the CSP tools |
| `GRAPHCERT_SOLVER_PREFIX`, `CSP_SOLVER_PREFIX` | `graphcert.py`, `run_case.py` | a command put in front of the CaDiCaL command line, for example `nice -n 10` or a job queue |
| `CADICAL` | `tools/sat/test/test_symcheck.py` | the CaDiCaL binary (default: `cadical` on your `PATH`) |

## Troubleshooting

| Symptom | Cause and fix |
|---|---|
| a kernel run fails with "Tactic `decide` proved that the proposition … is false" | the certificate is wrong; for SAT, usually a CNF whose clauses differ from the solver's file (order included). Regenerate the data with the mirror |
| a kernel run fails with "did not reduce to `isTrue` or `isFalse`" | either a check over ℚ evaluated to `false` (PSDCert's checks report a wrong certificate this way) or the kernel got stuck on well-founded recursion inside a checker; keep checkers structurally recursive |
| "(deterministic) timeout" or "maximum recursion depth has been reached" | add `set_option maxHeartbeats 0 in` in front of the kernel run, or `set_option maxRecDepth 100000 in` in front of the definition of a large literal; write rationals with ascriptions, `(-5/3 : ℚ)` |
| the machine swaps or Lean is killed during `lake build` | too many Lean processes at once: use `python3 scripts/build_sequential.py` |
| `lake build` prints nothing for many minutes, with the CPU idle | the disk is slow: Lake and Lean are reading Mathlib's files. Move the repository to an internal or solid-state disk |
| `lake env lean` reports that an imported module's `.olean` does not exist | build it first: `lake build Module.Name` |
| Lake wants to rebuild Mathlib | run `lake exe cache get` again; check that `lean-toolchain` and `lake-manifest.json` are unchanged |
| a pipeline stops at cake_lpr | cake_lpr did not print `s VERIFIED UNSAT`. Run it by hand on the CNF and the trimmed proof the pipeline left behind to see why; large proofs may need a bigger heap (`cake_lpr --CML_HEAP_SIZE=<MiB> CNF PROOF`) |
| `lrat2lean.py` rejects a proof | the proof contains RAT steps; produce it with CaDiCaL `--lrat` |
| `pip install cvxpy` tries to compile | your Python is newer than CVXPY's binary packages; make the environment with Python 3.11 to 3.14 (`python3.14 -m venv --clear .venv`, see [Python packages](#python-packages)) |
| an SOS tool stops with `ModuleNotFoundError` (`No module named 'numpy'`) although `pip install` succeeded | `.venv` was made again with another Python without `--clear`; run `python3.14 -m venv --clear .venv`, activate it and install again |
