# Lean certificates: solver output as Lean theorems

Five Lean 4 libraries, built on Mathlib, that turn the output of external solvers into theorems checked by the Lean
kernel: LRAT refutations from SAT solvers, witness tables found by search, and exact sum-of-squares and
positive-semidefinite certificates rounded from SDP solutions. Every theorem depends only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). Nothing is evaluated natively: there is no `native_decide`, no
`bv_decide` and no `Lean.ofReduceBool`, so the trusted base is Lean's kernel and Mathlib's definitions.

<!-- TODO(release-day): add the Zenodo DOI badge once the DOI exists:
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.NNNNNNNN.svg)](https://doi.org/10.5281/zenodo.NNNNNNNN) -->
[![build](https://github.com/metavert-io/lean-certificates/actions/workflows/build.yml/badge.svg)](https://github.com/metavert-io/lean-certificates/actions/workflows/build.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

The solvers and the Python scripts that drive them are not trusted. A CNF formula is generated inside Lean from the
mathematical data (a graph's edge list, a template and a minor condition), and the kernel replays the solver's proof
against that formula. An encoder is proved sound once, for every input, so a buggy script, solver or converter can
only make a check fail, never make a false statement pass.

| Library | What it proves | Example in this repository |
|---|---|---|
| [`SatCert`](SatCert/README.md) | `Unsat F` for a CNF `F` built in Lean, from an LRAT proof replayed by the kernel; verified CNF encodings (cardinality counters, compatible families, lex-leader symmetry breaking, reachability, bounded walks, order encodings) with bridges to `Finset.card` bounds | the Paley graph on 17 vertices has no 4-clique (plain, symmetry-broken, and in three segments) |
| [`CertCheck`](CertCheck/README.md) | large finite statements from a `Bool` checker the kernel runs once, with structural loops, witness tables and symmetry reduction | no three of 31 points `(x, x² mod 31)` are collinear; every residue mod 101 is a sum of two squares |
| [`GraphCert`](GraphCert/README.md) | exact chromatic, clique and independence numbers, homomorphism non-existence and perfect-matching (non-)existence for explicit graphs, stated with Mathlib's `SimpleGraph` definitions | Petersen graph: χ = 3, α = 4, no homomorphism to C₅, and the same for the Kneser graph K(5, 2); Grötzsch graph: χ = 4, ω = 2; two graphs without perfect matchings |
| [`CspPoly`](CspPoly/README.md) | that the polymorphisms of a finite (promise) template do or do not satisfy a minor condition (Siggers, Olšák, cyclic, weak near-unanimity, Hagemann–Mitschke chains, `Σ(A, I)`) | eight certificates, seven of them re-deriving published results, including "no Olšák polymorphism from C₅ to K₃" (a 3,062,740-clause encoding, certified from a 666-clause core) |
| [`PSDCert`](PSDCert/README.md) | `Matrix.PosSemidef`/`PosDef` from exact LDLᵀ or dyadic Cholesky certificates; polynomial inequalities from SOS and Positivstellensatz certificates; Lovász theta bounds on independent sets | Schur's inequality, a Motzkin-type form, AM–GM instances, a Bernstein certificate on the unit square, α(C₅ ⊠ C₅) ≤ 5, the tight rate of two gradient-descent steps |

The [`tools/`](tools/README.md) folder holds the untrusted side: Python generators that mirror the Lean encoders
clause for clause, pipelines that run the solvers and write Lean files, and a converter from LRAT to packed Lean data.
The [`data/`](data/README.md) folder holds the CNFs and trimmed proofs behind every example, so each certificate can be
re-checked with other tools or regenerated.

## Contents

- [Why use it](#why-use-it)
- [Install](#install)
- [Quick start](#quick-start)
- [Making a certificate of your own](#making-a-certificate-of-your-own)
- [Using it from another project](#using-it-from-another-project)
- [Repository map](#repository-map)
- [Documentation](#documentation)
- [How it works](#how-it-works)
- [Costs and limits](#costs-and-limits)
- [Prior art and credit](#prior-art-and-credit)
- [How this was made](#how-this-was-made)
- [How to cite](#how-to-cite)
- [Licence](#licence)
- [Contributing](#contributing)

## Why use it

- **Finite computations as Mathlib theorems.** A graph's chromatic number, a bound on a family of sets or a polynomial
  inequality, proved from a solver's certificate, lands on the definitions Mathlib users already work with
  (`SimpleGraph.chromaticNumber`, `Finset.card`, `Matrix.PosSemidef`), not on a separate formal model.
- **No native code in the trusted base.** Projects and venues that do not accept `native_decide`, `bv_decide` or the
  axioms that compiled evaluation adds can use these results.
- **Encoders proved once.** Each CNF encoding comes with an extension theorem (every object of interest satisfies the
  clauses after the auxiliary variables are set), the direction an UNSAT certificate needs, so a new certificate needs
  no new proof. The counters, reachability and bounded walks also have completeness theorems.

## Install

You need:

- [elan](https://github.com/leanprover/elan), the Lean toolchain manager. It reads `lean-toolchain` and installs the
  pinned Lean (v4.33.1), with its build tool Lake, the first time you run `lake` in the repository.
- git, about 8 GB of disk for Mathlib, its dependencies and their compiled files, and about 7 GB of free memory
  for each Lean process (most of it is Mathlib).
- Python 3.9 or later for the checks in `scripts/`; for making new certificates, also the packages and solvers listed
  under [Making a certificate of your own](#making-a-certificate-of-your-own).

```bash
git clone https://github.com/metavert-io/lean-certificates
cd lean-certificates
lake exe cache get        # download Mathlib's compiled files (a few GB) instead of building Mathlib
```

`lake exe cache get` also clones Mathlib and its dependencies at the commits pinned in `lake-manifest.json`. Build
the libraries afterwards, in full or one example at a time (next section).

## Quick start

Build one example and the modules it needs (a few minutes):

```bash
lake build GraphCert.Examples.Petersen
```

Lake prints some linter warnings on the way (style hints such as unused `simp` arguments); the build has succeeded
when it ends with `Build completed successfully`. Then save this as `Scratch.lean` at the root of the repository:

```lean
import GraphCert.Examples.Petersen

open GraphCert.Examples.Petersen

-- the Petersen graph needs exactly three colours
example : petersen.chromaticNumber = 3 := chromaticNumber_eq

-- the proof uses only the standard axioms
#print axioms chromaticNumber_eq
```

and check it with `lake env lean Scratch.lean`. It prints

```
'GraphCert.Examples.Petersen.chromaticNumber_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof behind `chromaticNumber_eq` is a 3-colouring table and a 15-hint LRAT refutation of "2-colourable", both
checked by the kernel ([docs/examples.md](docs/examples.md#0-reading-a-certificate-the-petersen-graph) walks
through it).

To build everything and audit the axioms of the 65 headline theorems:

```bash
lake build                          # all five libraries and every example
python3 scripts/check_axioms.py     # prints each theorem's axioms; fails on anything beyond the standard three
```

`lake build` compiles independent modules in parallel, one Lean process each, and each process needs 5.5–7 GB. On a
machine with less than about 32 GB of memory, run `python3 scripts/build_sequential.py` first: it builds the same
modules one at a time (6 to 10 minutes on a 2026 Apple-silicon desktop), after which `lake build` has nothing left to
do. More options are in the [usage guide](docs/usage.md#building).

## Making a certificate of your own

The SAT pipelines in `tools/` (graphs, CNF encodings, minor conditions) need Python 3.9 or later with the
`python-sat` package, and three programs on your `PATH`:
[CaDiCaL](https://github.com/arminbiere/cadical) (tested with 3.1.0),
[lrat-trim](https://github.com/arminbiere/lrat-trim) (0.2.1-rc3) and
[cake_lpr](https://github.com/tanyongkiam/cake_lpr), a formally verified LRAT checker used here as an extra gate.
[docs/usage.md](docs/usage.md#external-tools) shows how to build the three programs, and what the SOS and PSD tools
need instead (Python 3.11 to 3.14 with NumPy, SciPy, SymPy, python-flint and CVXPY). Then, for example, the chromatic
number of the Chvátal graph:

```bash
python3 -m venv .venv && source .venv/bin/activate
pip install python-sat
lake build GraphCert.ColorCnf
python3 tools/graphcert/graphcert.py certify chvatal --what chi --name Chvatal --out scratch
lake env lean scratch/Chvatal.lean
```

`graphcert.py` finds a 4-colouring with PySAT and a clique to precolour (the graph is triangle-free, so an edge), writes
the CNF "3-colourable with the two ends of that edge precoloured" exactly as `GraphCert.colorCNF` builds it, refutes it
with CaDiCaL, trims the proof, stops unless cake_lpr prints `s VERIFIED UNSAT`, packs the proof with
`tools/sat/lrat2lean.py` and writes a Lean file that proves `(ofEdges 12 E).chromaticNumber = 4`. Graphs can also be
read from JSON (`json:FILE` with `{"n": N, "edges": [...]}`). `tools/csp/run_case.py` does the same for minor
conditions, and `tools/sos/` for SOS and PSD certificates (see [`tools/README.md`](tools/README.md) and the
[worked examples](docs/examples.md)).

## Using it from another project

Add the package to your `lakefile.toml` (your project must use the same Lean and Mathlib versions, v4.33.1):

```toml
[[require]]
name = "lean_certificates"
git = "https://github.com/metavert-io/lean-certificates"
rev = "v1.0.0"
```

then run `lake update lean_certificates` and `lake exe cache get`, and import the modules you need
(`import GraphCert`, `import SatCert`, …). Lake builds the modules of this package that your files import. See the
[usage guide](docs/usage.md#using-the-libraries-from-your-own-project) for a `lakefile.lean` version.

## Repository map

```
SatCert/                 LRAT checker (KernelLrat), verified CNF encodings (Encodings), glue (Glue, GlueSeg)
  Examples/              the Paley graph on 17 vertices: plain, symmetry-broken, segmented
CertCheck/               finite checks: loops with fuel, witness tables, symmetry reduction; Examples.lean
GraphCert/               graphs from edge lists, witness tables, colouring/homomorphism/independence encoders,
                         Tutte barriers
  Examples/, Test/       Petersen, Grötzsch, graphs without perfect matchings; negative controls
CspPoly/                 polymorphisms and minor conditions: reason-tagged encoding, table checker (Basic.lean)
  Examples/              eight certificates
PSDCert/                 LDLᵀ and dyadic Cholesky checks, polynomials, SOS/Positivstellensatz, Lovász theta
  Examples/              eleven certificates
SatCert.lean, …          one root module per library, importing its core modules
tools/                   the untrusted Python side (tools/README.md)
  sat/                   lrat2lean.py, satenc.py (mirrors), symcheck_cnf.py, dimacs_strict.py, tests, examples
  graphcert/             graphcert.py (the certify pipeline), mkexamples.py, templates/
  csp/                   cspenc.py, conditions.py, cases.py, run_case.py, witness.py
  sos/                   sos.py, psd.py, bernstein.py, choldd.py, emit_lean.py, certcheck.py, exact.py, examples/
data/                    CNFs, trimmed proofs, verdicts and records behind the examples (data/README.md)
scripts/                 check_axioms.py, check_data.py, build_sequential.py; check-public.sh (maintainers'
                         pre-publication check for personal data and secrets)
docs/                    usage guide, API reference, worked examples
.github/workflows/       CI: build, no sorry, axioms, standalone data files; Python checks
lakefile.toml            the Lake package: five libraries; Mathlib v4.33.1 (lake-manifest.json, lean-toolchain)
```

## Documentation

- [docs/usage.md](docs/usage.md): installing, building and checking; using the libraries from your own project;
  making certificates of each kind; the external tools; troubleshooting.
- [docs/reference/](docs/reference/README.md): the API of every module (SatCert, CertCheck, GraphCert, CspPoly,
  PSDCert) and of the Python tools, with what each declaration or command does and how they fit together.
- [docs/examples.md](docs/examples.md): worked examples, from a finite check written by hand to SAT, CSP and SOS
  certificates produced by the pipelines.
- The README of each library ([SatCert](SatCert/README.md), [CertCheck](CertCheck/README.md),
  [GraphCert](GraphCert/README.md), [CspPoly](CspPoly/README.md), [PSDCert](PSDCert/README.md)) gives a one-page
  overview, and [CHANGELOG.md](CHANGELOG.md) lists the releases.

## How it works

```
mathematical data ──► Lean generator (proved sound) ──► CNF F
        │                                                  │
        └──► Python mirror (same clauses, same order) ──► DIMACS ──► CaDiCaL ──► lrat-trim ──► cake_lpr
                                                                         │
                                  lrat2lean.py: packed proof steps ◄─────┘
                                                   │
                          kernel: SatGlue.checkL F steps = true   (decide +kernel)
                                                   │
                  SatGlue.checkL_sound + the encoder's theorem ──► the statement about Mathlib objects
```

- **The checker** (`SatCert.KernelLrat`) is an LRAT/RUP checker written with recursors and the kernel's
  GMP-accelerated `Nat` operations, with a soundness proof. `decide +kernel` makes the kernel evaluate it once.
- **The glue** (`SatCert.Glue`) loads the clauses of a Lean list under their DIMACS numbers, so LRAT hints refer to the
  same clauses Lean generated. Proofs too large for one declaration are split into segments (`SatCert.GlueSeg`); each
  segment is its own declaration, so the kernel frees its memory in between.
- **The encoders** (`SatCert.Encodings`, `GraphCert.ColorCnf`, `GraphCert.HomCnf`, `GraphCert.IndepCnf`,
  `CspPoly.Basic`) come with soundness theorems that turn `Unsat F` into the statement about the objects. CSP
  certificates go further: every clause carries a *reason* checked by a Boolean test, and any list of valid reasons
  may be used, so a certificate contains only an unsatisfiable core.
- **Witness tables** (`CertCheck`, `GraphCert.Witness`, `CspPoly.checkTab`) are checked by structurally recursive
  `Bool` functions with one soundness lemma each.
- **Real arithmetic** (`PSDCert`) is reduced to exact rational arithmetic on list literals: an LDLᵀ factorisation, a
  Cholesky factor with a diagonally dominant remainder, or a polynomial identity in normal form.

## Costs and limits

Measured on one 2026 Apple-silicon desktop with Lean 4.33.1:

- Importing Mathlib costs about 3–5 s and 5.5 GB per Lean process; most example modules compile in 5–35 s.
- Kernel replay of LRAT proofs costs roughly 1 ms and 0.2 MB per hint, plus about 0.3 ms per clause of the CNF. The
  largest example here, C₅ → K₃ (4,536 hints against 666 clauses), compiles in 33 s with a peak of 6.2 GB. Proofs
  above about 30,000 hints should be segmented. Nothing in this repository has been tested on proofs with millions of
  hints: kernel-only checks of that size exist (NativeTrust, below, reports one of 9.04 million hints), and tools that
  run a compiled checker reach further still, at the price of trusting the compiler.
- Only RUP steps are supported: CaDiCaL's `--lrat` output qualifies; proofs with RAT, PR or SR steps do not.
- Encodings can be large before trimming: a 6-ary condition on a 16-edge digraph already has 335 million clauses.
  Symmetry reduction of the polymorphism encoding is not implemented.
- `GraphCert`'s colouring encoder breaks symmetry only by precolouring a clique; lex-leader symmetry breaking is
  available for the cardinality encodings (`card_lt_of_unsat_lex`) but not yet wrapped for colourings.
- `CspPoly` states single-symbol conditions on `Fin` functions and multi-symbol conditions on lists (`Solves`);
  pp-constructability itself is not formalised.
- `PSDCert` checks rational data only; the SDP solve, rounding and facial reduction in `tools/sos/` can fail to find a
  certificate (they report why), and a certificate for a tight inequality needs an exactly singular Gram matrix.
- The Python mirrors are tested against the Lean generators on many inputs, but they are not verified; if a mirror
  and its Lean generator disagree, the kernel check fails.

## Prior art and credit

Checking SAT certificates in proof assistants is established work, and several pieces here have close relatives.
What follows is what we found in searches of December 2026; corrections are welcome.

**LRAT checking in Lean.** Lean's own `bv_decide` (Std.Tactic.BVDecide, from LeanSAT) checks LRAT proofs with a
verified checker run as compiled code, so it trusts the compiler and adds an axiom for the evaluation. Mathlib's
`lrat_proof` (Mario Carneiro) turns an LRAT proof into a kernel-checked proof term. Kernel-evaluated checkers like ours
also exist in NativeTrust ([tejasvi/native-trust](https://github.com/tejasvi/native-trust), the largest public
kernel-only check we know of, with 9.04 million hints), LeanPool's QECCertificates
([LeanPool/lean-pool](https://github.com/LeanPool/lean-pool)), the kernel mode of
[lrat-catcher](https://github.com/leansolving/lrat-catcher) (Stefan Szeider, *Streaming LRAT Certificates into Lean
Theorems*, arXiv:2607.00815) and [cslib-frontier](https://github.com/cslib-community/cslib-frontier)
(`checkLRATKernel`, also handling RAT and PR steps). `SatCert.KernelLrat` itself was first published with a proof of
Erdős Problem #609 for four colours ([metavert-io/erdos-609-f4](https://github.com/metavert-io/erdos-609-f4)). The
checker is not new.

**Verified encodings.** [Trestle](https://github.com/FormalSAT/trestle) (Cayden Codel, Jeremy Avigad, Marijn Heule and
others; *Verified Encodings for SAT Solvers*, FMCAD 2023), used for the end-to-end verification of Keller's conjecture
(ITP 2026), verifies at-most-one, at-most-k and exactly-one encodings; LeanPool's QECCertificates verifies Sinz's
counter and XOR chains; Lean core verifies Tseitin's transformation; EmptyHexagonLean (Bernardo Subercaseaux and
others, ITP 2024) verified its encoding and took cake_lpr's verdict as an axiom;
[LeanSMS](https://github.com/leansolving/leansms) verifies Sinz's at-most-k and at-least-k counters with soundness and
completeness, proves its symmetry-breaking clauses (lex-minimality under vertex permutations of a graph's edge
variables) sound, and turns LRAT checks into non-existence theorems for graphs (its instance theorems use
`native_decide`); [LeanCSP](https://github.com/leansolving/leancsp) compiles CSPs to pseudo-Boolean constraints
through a verified order encoding; [pb-catcher](https://github.com/leansolving/pb-catcher) (formerly PBLean) proves
VeriPB's dominance and redundance rules sound, which covers lex-leader symmetry breaking at the pseudo-Boolean level;
cslib-frontier has colouring and independent-set CNFs tied to Mathlib's notions, one-hot CSP encodings, and
lex-leader symmetry breaking certified through VeriPB's dominance rule. What `SatCert.Encodings` adds, as far as we
found: a verified totalizer (Bailleux and Boufkhad's), order encodings into CNF, reachability, acyclicity and
bounded-walk encodings, lex-leader coverage for any list of symmetries of a CNF, stated on CNF assignments with a
kernel-checkable symmetry test, and bridges from `Unsat` to `Finset.card` bounds, all in one kernel-reducible coding
with extension theorems (and completeness theorems for the counters, reachability and bounded walks). It also
reproduces pysat's sequential counter clause for clause.

**Graph certificates.** Vasily Nesterov's Hadwiger–Nelson formalisation
([vasnesterov/HadwigerNelson](https://github.com/vasnesterov/HadwigerNelson), 2024) encodes colourability of a graph
as a CNF with a proved bridge to Mathlib's `SimpleGraph.Colorable` and checks Heule's 510-vertex graph through
LeanSAT (with `Lean.ofReduceBool`); GraphCert's colouring encoder follows the same idea inside the kernel.
cslib-frontier proves a colouring CNF equivalent to Mathlib's colourings and certifies clique numbers from VeriPB
proofs with `decide +kernel`, and has Tutte–Berge barrier certificates. LeanCSP proves value-precedence colour
symmetry breaking sound for graph colouring and other colour-symmetric CSPs. lrat-catcher and pb-catcher
(arXiv:2602.08692) import large SAT and pseudo-Boolean certificates through native evaluation; Glauco Rampone's
[G64](https://github.com/glaucorampone/G64) certifies a 4-chromatic graph of girth 6 on 64 vertices with
`native_decide`; *Small Ramsey numbers in Lean* (arXiv:2612.04412) checks witness graphs with a verified clique search.
What GraphCert adds is modest: one small library, kernel-only, on Mathlib's definitions, that gives exact chromatic,
clique and independence numbers and homomorphism non-existence from witness tables plus LRAT refutations, with a
proved clique-precolouring symmetry breaking, cardinality encodings for α and ω, and transfer along isomorphisms.

**Polymorphisms and minor conditions.** cslib-frontier has polymorphisms, the Inv–Pol Galois connection and
Schaefer's dichotomy; Google DeepMind's [formal-papers](https://github.com/google-deepmind/formal-papers) has
polymorphism minions, free structures, minion tests and the loop lemma for promise CSPs; Mathlib has valued CSPs and
fractional polymorphisms; Yuval Filmus's [Polymorphisms](https://github.com/YuvalFilmus/Polymorphisms) repository
formalises his work on aggregation with hand proofs. None of these has named minor identities with decision
procedures. We found no proof assistant in which the non-existence of polymorphisms satisfying a minor condition is
certified by SAT, which is what `CspPoly` adds. The
example results are not new: they re-derive theorems of Siggers (2010), Kearnes, Marković and McKenzie (2014), Barto,
Bulín, Krokhin and Opršal (*Algebraic approach to promise constraint satisfaction*, J. ACM 2021) and Florian Starke
(PhD thesis, arXiv:2402.16729); the only one not in the literature, `C202NotSigmaC3`, is easy by hand.

**PSD and SOS certificates.** Exact SOS certificates in proof assistants go back to John Harrison's work in HOL Light
(2007) and to ValidSDP in Coq (Érik Martin-Dorel and Pierre Roux, 2017). In Lean, cslib-frontier checks exact
rational LDLᵀ certificates with `decide +kernel` and proves the Lovász theta theory (including Θ(C₅) = √5), and a
sum-of-squares tactic has been proposed for Mathlib. We did not survey this area as thoroughly as the others. What
`PSDCert` offers is a kernel-checked route from an SDP solution to a Lean theorem: Positivstellensatz identities
checked by normal forms, dyadic Cholesky factors with diagonally dominant remainders, theta bounds on independent sets,
a Gram-matrix form for performance-estimation proofs, and the rounding, exact projection (Peyrl–Parrilo) and facial
reduction pipeline that produces the data.

**Classical results in the examples.** The Paley graph on 17 vertices has no 4-clique (with its self-complementarity,
the classical lower bound R(4, 4) > 17); the Petersen, Grötzsch, Chvátal and Kneser graphs have the invariants
stated; Schur's inequality, Motzkin's form, AM–GM, Lovász's bound θ(C₅ ⊠ C₅) ≤ 5 (1979) and the gradient-descent rate
L‖x₀ − x*‖²/(4N + 2) of Yoel Drori and Marc Teboulle (2014) are textbook results reproved through certificates.

**Tools used and not included.** CaDiCaL and lrat-trim (Armin Biere and others), cake_lpr (Yong Kiam Tan and others),
PySAT (Alexey Ignatiev, Antonio Morgado, Joao Marques-Silva), nauty (Brendan McKay and Adolfo Piperno), CVXPY with
Clarabel and SCS, python-flint, SymPy, NumPy, SciPy and NetworkX.

## How this was made

The Lean libraries, the Python tools and this documentation were written by AI coding agents (Anthropic's Claude Code;
some helper lemmas in `SatCert.Encodings` by OpenAI's Codex) under the direction of Jon Radoff, as tooling for
machine-checked proofs. Every theorem is checked by Lean's kernel, and the axiom audit runs in CI. The code has not
been reviewed by a human expert; the Python tools are not verified, which the design tolerates (see *How it works*),
but their bugs can still waste your time.

## How to cite

Please cite the repository; [`CITATION.cff`](CITATION.cff) has the details (GitHub's "Cite this repository" button
reads it), and a Zenodo DOI will be added with the first release.

> Jon Radoff. *Lean certificates: solver output as Lean theorems* (version 1.0.0), 2026.
> https://github.com/metavert-io/lean-certificates

<!-- TODO(release-day): once Zenodo has minted the DOI, add it to the entry below (doi = {10.5281/zenodo.NNNNNNNN},
with Zenodo as the repository), replace "a Zenodo DOI will be added with the first release" above with the DOI, and
check the year against the release date. -->
```bibtex
@software{radoff_lean_certificates_2026,
  author    = {Radoff, Jon},
  title     = {Lean certificates: solver output as Lean theorems},
  year      = {2026},
  version   = {1.0.0},
  url       = {https://github.com/metavert-io/lean-certificates}
}
```

## Licence

Everything in this repository is licensed under the [MIT License](LICENSE), © 2026 Metavert LLC: the Lean libraries
and their examples, the Python tools, the scripts, the data, the CI configuration and the documentation (this README,
the README of each library and of [`tools/`](tools/README.md) and [`data/`](data/README.md),
[`CHANGELOG.md`](CHANGELOG.md), [`CONTRIBUTING.md`](CONTRIBUTING.md) and everything in [`docs/`](docs/)) alike.

There are no exceptions: the repository contains no third-party code or text, so no file in it is under another
licence. Mathlib (Apache License 2.0) and its dependencies are fetched by Lake at the pinned commits and are not
included; the tools call, but do not include, the solvers and Python packages listed in [`NOTICE`](NOTICE).

## Contributing

Issues and pull requests are welcome: bug reports, new certificates, new encodings with their extension and
completeness theorems, and corrections to the prior-art notes. [`CONTRIBUTING.md`](CONTRIBUTING.md) says how to build,
test and run the checks before you open a pull request. Contributions are accepted under the MIT License, like
everything else here.
