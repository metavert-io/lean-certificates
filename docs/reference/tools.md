# Tools reference

Everything in [`tools/`](../../tools) runs outside Lean and is **not trusted**: the kernel re-checks whatever these
scripts produce against data that Lean generates itself, so a bug here can make a check fail but cannot make a false
theorem pass. Run the scripts from the repository root, as `python3 tools/<folder>/<script>.py …`; each one starts
with a docstring that repeats its command line. Requirements are in the [usage guide](../usage.md#external-tools).

## tools/sat: SAT certificates

| Command | What it does |
|---|---|
| `python3 tools/sat/lrat2lean.py CNF PROOF.lrat NAME [--per N]` | writes (to stdout) a trimmed LRAT proof as packed Lean data, `def <NAME>D : List Nat := [...]` and `noncomputable def <NAME> : List Nat := KernelLrat.unpackC w per n <NAME>D`, for `SatGlue.checkL F <NAME>`. Clause `j` of the CNF keeps identifier `j`; added clauses get `|F| + 1, |F| + 2, …`; deletions are dropped. Reads binary or ASCII LRAT; rejects RAT steps (negative hints). Statistics go to stderr |
| `python3 tools/sat/lrat2lean.py CNF PROOF.lrat NAME --segments H --cnf-name F` | the same proof cut into segments of about `H` hints, with the interface clauses, one `theorem NAME_segJ : SatGlue.checkSegL F … = true := by decide +kernel` per middle segment, `NAME_fin` for the last and `NAME_unsat : SatEncodings.Unsat F` chaining them |
| `python3 tools/sat/satenc.py --selftest` | checks the Python mirrors: pysat's counters against pysat itself, and the meaning of every counter on all assignments of small inputs (needs `python-sat`). As a library, `satenc` provides `sinz_at_most`, `sinz_at_least`, `pysat_at_most`, `pysat_at_least`, `seq_at_least_down`, `family_cnf`, `lex_chain`, `tot_at_most`, `tot_at_least` (the Lean generators of the same names in `SatEncodings`, clause for clause) and `write_dimacs` |
| `python3 tools/sat/symcheck_cnf.py CNF [options]` | finds symmetries of a tagged CNF with nauty (`dreadnaut`; networkx for tiny inputs), re-verifies each one, and writes lex-leader chains in the exact format of `SatEncodings.lexChains` (`--emit-cnf`), a JSON report with the proof obligations a Lean proof must discharge (`--emit-json`) and an optional orbit-split certificate (`--split-cert`). Clause tags come from a `CNF.fam` sidecar (one tag per clause) or `c tag NAME` comment lines; `--families` selects the symmetric clauses, `--primary` the variables the chains range over, `--counted` the variables a counter counts |
| `python3 tools/sat/examples/mk_paley17.py OUT.cnf` | writes the CNF of `SatCert/Examples/Paley17.lean` (`familyCNF 17 4` for the Paley graph) |
| `python3 tools/sat/test/test_dimacs_strict.py` | tests the strict DIMACS reader |
| `python3 tools/sat/test/test_symcheck.py` | tests `symcheck_cnf.py` on synthetic CNFs (needs `networkx`, `python-sat` and CaDiCaL; uses `dreadnaut` when installed) |

`dimacs_strict.py` is a library (`read(path) -> (nvars, clauses)`, `count(path)`): one strict DIMACS reader that
refuses anything a solver and a converter could read differently (a second header, a stray carriage return, a wrong
clause count), used by `lrat2lean.py`.

## tools/graphcert: graph certificates

`python3 tools/graphcert/graphcert.py COMMAND …`, with graphs given as `petersen`, `grotzsch`, `chvatal`,
`cycle:N`, `complete:N`, `mycielski:SPEC`, `kneser:N:K`, `paley:Q` or `json:PATH` (a file holding
`{"n": N, "edges": [[a, b], ...]}`):

| Command | What it does |
|---|---|
| `info GRAPH` | prints the number of vertices and edges, a greedy clique and the degree range (JSON) |
| `color-cnf GRAPH K OUT.cnf [--pre a,b,…]` | writes `GraphCert.colorCNF n K E pre` as DIMACS, clause for clause |
| `hom-cnf GRAPH TARGET OUT.cnf` | writes `GraphCert.homCNF n m E F` |
| `indep-cnf GRAPH K OUT.cnf`, `clique-cnf GRAPH K OUT.cnf` | write `familyCNF n K (indepCompat E) []` and `familyCNF n K (adjB E) []` |
| `certify GRAPH --what chi\|alpha\|omega\|nohom [--target TARGET] --name NAME --out DIR` | the whole pipeline: finds the value and a witness with PySAT, writes the CNF of the next case, refutes it with CaDiCaL (`--lrat`), trims the proof with lrat-trim, stops unless cake_lpr prints `s VERIFIED UNSAT`, converts the proof with `lrat2lean.py` and writes `DIR/NAME.lean` (a module in the namespace `GraphCert.Examples.NAME`) and `DIR/NAME.json` (the record: graph, value, witness, SHA-256 of the CNF and of the proof, times, cake_lpr's verdict) |

When the chromatic number equals the size of the clique found, `certify --what chi` stops and says so: then
`cliqueOK` and `colOK` prove it without SAT (`GraphCert.chromaticNumber_eq_of_cliqueOK`). The solver binaries are
taken from `$GRAPHCERT_SATBIN` if set, else from `PATH`; `$GRAPHCERT_SOLVER_PREFIX`, if set, is put in front of the
CaDiCaL command line (for example a job queue).

`python3 tools/graphcert/mkexamples.py [OUT_DIR]` assembles `GraphCert/Examples/{Petersen,Grotzsch}.lean` from the
records in `data/graphcert/` and the templates in `tools/graphcert/templates/` (default output: `GraphCert/Examples`).

## tools/csp: polymorphism certificates

| Command | What it does |
|---|---|
| `python3 tools/csp/run_case.py CASE [--out DIR] [--cap S] [--rounds K] [--no-amo]` | the non-existence pipeline for one case of `cases.py`: writes the full reason-tagged CNF, solves it with CaDiCaL (`--lrat`, time limit `--cap` seconds, default 600), trims the proof, keeps the clauses used as hints as an UNSAT core with their reasons, repeats on the core (`--rounds`, default 2), requires `s VERIFIED UNSAT` from cake_lpr on the final core, and writes `cert.lean` (a module importing `CspPoly.Basic`), `reasons.json`, `summary.json`, the CNFs and the trimmed proofs to `DIR` (default `./work/CASE`). Exit 0 when UNSAT and verified, 10 when SAT (the model is in `model.txt`) |
| `python3 tools/csp/conditions.py cond HOST NAME [ARGS] [--cap S]` | a quick SAT check of "`Pol(HOST)` satisfies the named condition" (`cyclic N`, `wnu N`, `hm N`, `olsak`, `siggers4`, `siggers6`), with an independent check of any model found; not a certificate |
| `python3 tools/csp/conditions.py sigmaAI HOST TARGET OBST [--cap S]` | the same for `Σ(TARGET, OBST)` |
| `python3 tools/csp/witness.py HOST CONDNAME [ARGS]` | solves the condition, checks the model and prints a Lean `def tab : List (List ℕ)` for an existence proof with `checkTab` (as in `CspPoly/Examples/C2ppHM4.lean`) |

Hosts (digraphs on `0 … n − 1`): `C2pp` (Starke's `C₂^{++}`), `C202` (`C₂^{0,2}`), `C2`, `C3` (directed cycles),
`K3`, or any digraph written as `n:u-v,u-v,…`. The cases of `run_case.py` are `k3_siggers4`, `k3_siggers6`,
`k3k4_olsak`, `k3k5_olsak`, `c5k3_olsak`, `c202_hm4` and `c202_sigma_c2pp_c3`; a new case needs its Python template
and condition in `cases.py` together with the matching Lean definitions `T` and `C` (only the Lean side is checked, so
a mismatch makes the check fail). `cspenc.py` is the encoding itself (`reasons(T, C, amo=…)`, `clause(T, C, r)`),
mirroring `CspPoly.Reason`. CaDiCaL, lrat-trim and cake_lpr come from `$CSP_SATBIN` if set, else from `PATH`;
`$CSP_SOLVER_PREFIX` works like `$GRAPHCERT_SOLVER_PREFIX`.

## tools/sos: SOS, PSD, Bernstein and theta certificates

These need NumPy, SciPy, SymPy, python-flint and CVXPY with the Clarabel solver (SCS as a fallback); see the
[usage guide](../usage.md#external-tools). Certificates are JSON files with exact rationals written as strings.

| Command | What it does |
|---|---|
| `python3 tools/sos/sos.py SPEC.json -o CERT.json [--solver CLARABEL\|SCS] [-q]` | a sum-of-squares or Positivstellensatz certificate for `m·p = ∑ σ_b g_b + ∑ λ_j h_j`: bases (half Newton polytope), an SDP solve, rounding to rationals, exact projection onto the affine constraints (Peyrl–Parrilo), facial reduction when the margin is zero, exact LDLᵀ, and an independent re-check with `certcheck.py` |
| `python3 tools/sos/psd.py SPEC.json -o CERT.json [--solver …] [-q]` | an exact PSD certificate for a rational matrix (`"mode": "plain"`) or for a point of an affine matrix family (`"mode": "family"`, used for theta bounds) |
| `python3 tools/sos/bernstein.py SPEC.json -o CERT.json [-q]` | a Bernstein (or Handelman) certificate for a polynomial on a box, in the same JSON format as `sos.py` |
| `python3 tools/sos/choldd.py CERT.json -o CERT_CHOL.json` | replaces exact LDLᵀ factors of positive definite blocks by dyadic Cholesky factors (`PSDCert.checkCholDDZ`) |
| `python3 tools/sos/certcheck.py CERT.json [--spec SPEC.json]` | an independent re-check with Python's `fractions` only (no code shared with the generators); exit 0 when valid |
| `python3 tools/sos/emit_lean.py CERT.json -o OUT.lean [--name NAME] [--route kernel\|ring] [--identity normal\|support] [--psd] [--theta ADJ] [--no-lib] [--epilogue FILE]` | writes a Lean module. Kernel route (default): the data, `cert_ok` by `decide +kernel` and `cert_nonneg` (or, with `--psd`, `cert_posSemidef`/`cert_posDef`; with `--theta ADJ`, `indep_card_le` for the graph given by the Lean term `ADJ : ℕ → ℕ → Bool`), importing `PSDCert.Basic`. Ring route: the identity by `ring` and `positivity`, importing only Mathlib. `--no-lib` writes the certificate section without the import; `--epilogue` appends a file |

`sos.py` specifications (JSON): `vars` (variable names), `p` (the polynomial, as text SymPy can parse), and optionally
`ineqs` (`gᵢ ≥ 0`), `eqs` (`hⱼ = 0`), `products` (also products of the inequalities), `degree`, `homogeneous`,
`lhs_multiplier` (certify `m·p` instead of `p`), `zeros` (points where `m·p` vanishes, or `"auto"`), `newton`,
`facial_reduction`, `mode: "bernstein"` and `rounding`. The docstring of `sos.py` describes every field; the
examples in `tools/sos/examples/` cover each kind:

| Folder | Specifications |
|---|---|
| `worked/` | `amgm2`: the smallest complete example |
| `quartic/`, `amgm/`, `schur/` | plain SOS, Positivstellensatz on the orthant, a certificate with a multiplier |
| `facial/` | tight inequalities that need facial reduction (Motzkin-type, irrational zeros) |
| `bernstein/` | polynomials on boxes |
| `theta/` | Lovász theta specifications for `psd.py` (`gen_theta_specs.py` writes them) |
| `pep/` | `pep_gd.py`: exact performance-estimation certificates for gradient descent |
