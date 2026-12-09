# Changelog

All notable changes to this project are listed here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/).

## [1.0.0] - 2026-12-10

First public release. Lean v4.33.1, Mathlib v4.33.1.

### Lean libraries

- `SatCert`: a kernel-evaluable LRAT (RUP) checker with a soundness proof (`KernelLrat`, first published with
  [metavert-io/erdos-609-f4](https://github.com/metavert-io/erdos-609-f4)); CNF semantics and verified encodings with
  extension theorems (Sinz's and pysat's sequential counters, a down counter, a totalizer, compatible families,
  lex-leader symmetry breaking, reachability and acyclicity, bounded walks, order encodings), and completeness
  theorems for the counters, reachability and bounded walks;
  bridges from `Unsat` to `Finset.card` bounds (`card_lt_of_unsat` and its variants); replay of a CNF built in Lean
  (`SatGlue.checkL`) and segmented replay for large proofs (`checkSegL`, `checkFinL`). Examples: the Paley graph on
  17 vertices has no 4-clique (plain, symmetry-broken, segmented).
- `CertCheck`: loops with fuel, witness tables and symmetry reduction for large finite checks. Examples: no three of
  the 31 points `(x, x² mod 31)` are collinear; every residue mod 101 is a sum of two squares.
- `GraphCert`: graphs from edge lists on Mathlib's `SimpleGraph`; witness tables for colourings, cliques,
  independent sets, homomorphisms and perfect matchings; verified encoders for colourings (with proved clique
  precolouring), homomorphisms, independent sets and cliques; Tutte barrier certificates. Examples: the Petersen,
  Kneser K(5, 2) and Grötzsch graphs, two graphs without perfect matchings, negative controls.
- `CspPoly`: templates, minor conditions and named identities (Siggers, Olšák, cyclic, weak near-unanimity,
  Hagemann–Mitschke chains, `Σ(A, I)`); a reason-tagged CNF encoding whose UNSAT cores certify non-existence
  (`not_solves`, `no_pol_of_unsat`); operation tables for existence (`checkTab`). Eight example certificates, seven
  of which re-derive published results.
- `PSDCert`: exact LDLᵀ and dyadic Cholesky certificates for `Matrix.PosSemidef`/`PosDef`; sum-of-squares and
  Positivstellensatz certificates for polynomial inequalities; Lovász theta bounds; the Gram form for
  performance-estimation proofs. Eleven example certificates.

### Tools, data and checks

- `tools/`: Python mirrors of the Lean encoders, the certificate pipelines for graphs (`graphcert.py certify`) and
  minor conditions (`run_case.py`), the LRAT converter (`lrat2lean.py`), the symmetry finder (`symcheck_cnf.py`),
  and the SDP pipeline for SOS, PSD, Bernstein and theta certificates (`sos.py`, `psd.py`, `bernstein.py`,
  `choldd.py`, `emit_lean.py`, `certcheck.py`). None of them is trusted.
- `data/`: the CNFs, trimmed proofs, cake_lpr verdicts and records behind every example.
- `scripts/`: `check_axioms.py` (65 headline theorems), `check_data.py` (data agree with the Lean files),
  `build_sequential.py` (one module at a time, for machines with little memory).
- Documentation: README, usage guide, API reference and worked examples in `docs/`, `CONTRIBUTING.md`.
- CI: full build, no `sorry`, axiom audit, standalone data files, Python checks.

[1.0.0]: https://github.com/metavert-io/lean-certificates/releases/tag/v1.0.0
