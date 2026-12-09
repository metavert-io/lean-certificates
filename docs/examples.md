# Worked examples

Build the libraries first (`lake build`, or `python3 scripts/build_sequential.py` on a machine with less memory; see
the [usage guide](usage.md#building)). Each example below runs from the root of the repository and writes its files to
`scratch/`, which git ignores:

```bash
mkdir -p scratch
```

| Example | Needs, besides Lean |
|---|---|
| [0. Reading a certificate: the Petersen graph](#0-reading-a-certificate-the-petersen-graph) | nothing |
| [1. A finite check written by hand (CertCheck)](#1-a-finite-check-written-by-hand-certcheck) | Python 3 (any search will do) |
| [2. Graph invariants from witness tables (GraphCert)](#2-graph-invariants-from-witness-tables-graphcert) | nothing |
| [3. A graph certificate from the SAT pipeline (GraphCert)](#3-a-graph-certificate-from-the-sat-pipeline-graphcert) | Python with `python-sat`; CaDiCaL, lrat-trim and cake_lpr |
| [4. A SAT certificate for your own encoding (SatCert)](#4-a-sat-certificate-for-your-own-encoding-satcert) | the same, and nauty for the last part |
| [5. Polymorphisms and minor conditions (CspPoly)](#5-polymorphisms-and-minor-conditions-csppoly) | the same as 3 |
| [6. Polynomial inequalities and PSD matrices (PSDCert)](#6-polynomial-inequalities-and-psd-matrices-psdcert) | Python 3.11 to 3.14 with the SOS packages |

The [usage guide](usage.md#external-tools) explains how to install the Python packages and the three solver
programs. With a virtual environment, activate it first (`source .venv/bin/activate`).

## 0. Reading a certificate: the Petersen graph

Open [`GraphCert/Examples/Petersen.lean`](../GraphCert/Examples/Petersen.lean). Its first theorem is assembled from
five pieces:

```lean
def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), …]   -- the edge list
abbrev petersen : SimpleGraph (Fin 10) := ofEdges 10 E                   -- a Mathlib SimpleGraph
def col3 : List ℕ := [0, 1, 0, 2, 1, 1, 2, 2, 0, 0]                        -- a 3-colouring, found by a solver
noncomputable def chiSteps : List Nat := KernelLrat.unpackC 6 333 35 chiStepsD   -- an LRAT proof, packed

theorem col3_ok : colOK 10 3 E col3 = true := by decide +kernel  -- the kernel checks the colouring
theorem edge01_ok : cliqueOK 10 E [0, 1] = true := by decide +kernel
theorem chi_cert : SatGlue.checkL (colorCNF 10 2 E [0, 1]) chiSteps = true := by decide +kernel

theorem chromaticNumber_eq : petersen.chromaticNumber = 3 :=
  chromaticNumber_eq_of_checkL col3_ok chi_cert edge01_ok (by decide)
```

- `col3_ok` gives `χ ≤ 3` (`GraphCert.colOK` checks every edge and every colour).
- `chi_cert` replays a 15-hint refutation of `colorCNF 10 2 E [0, 1]`, "the graph has a 2-colouring in which
  vertices 0 and 1 get colours 0 and 1". The CNF is built in Lean from `E`, not read from a file.
- `chromaticNumber_eq_of_checkL` combines them. Its proof uses the theorem that fixing the colours of a clique loses
  no colouring (`exists_coloring_pre`) and the soundness of the encoder, both proved once in `GraphCert.ColorCnf`.

Everything else was proved once in the library: this file only asks the kernel to evaluate `colOK`, `cliqueOK` and
`SatGlue.checkL` on these literals. `#print axioms GraphCert.Examples.Petersen.chromaticNumber_eq` shows that nothing
beyond the standard axioms is used.

## 1. A finite check written by hand (CertCheck)

Goal: every natural number below 30 is a sum of four squares, from a table with one witness per number. Make the
table with any search, for example

```bash
python3 -c "print([next((a,b,c,d) for a in range(6) for b in range(6) for c in range(6) for d in range(6) if a*a+b*b+c*c+d*d==n) for n in range(30)])"
```

and save this file as `scratch/FourSquares.lean`, with the printed list as `w4`:

```lean
import CertCheck.Basic

open CertCheck

/-- The certificate: entry `n` is `(a, b, c, d)` with `a² + b² + c² + d² = n`. -/
def w4 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 1, 1), (0, 0, 0, 2), (0, 0, 1, 2), (0, 1, 1, 2), (1, 1, 1, 2),
   (0, 0, 2, 2), (0, 0, 0, 3), (0, 0, 1, 3), (0, 1, 1, 3), (0, 2, 2, 2), (0, 0, 2, 3), (0, 1, 2, 3), (1, 1, 2, 3),
   (0, 0, 0, 4), (0, 0, 1, 4), (0, 0, 3, 3), (0, 1, 3, 3), (0, 0, 2, 4), (0, 1, 2, 4), (0, 2, 3, 3), (1, 2, 3, 3),
   (0, 2, 2, 4), (0, 0, 0, 5), (0, 0, 1, 5), (0, 1, 1, 5), (1, 1, 1, 5), (0, 0, 2, 5)]

/-- The checker: one entry per number below 30, and each entry is a witness. -/
def check4 : Bool :=
  (w4.length == 30) &&
    allHints (fun n w => w.1 * w.1 + w.2.1 * w.2.1 + w.2.2.1 * w.2.2.1 + w.2.2.2 * w.2.2.2 == n) 0 w4

/-- Soundness, proved once for every table. -/
theorem check4_sound (h : check4 = true) :
    ∀ n < 30, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  simp only [check4, Bool.and_eq_true, beq_iff_eq] at h
  intro n hn
  obtain ⟨w, hw⟩ := allHints_sound _ w4 0 h.2 n (Nat.zero_le n) (by rw [h.1]; omega)
  refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, ?_⟩
  simp only [sq]
  exact beq_iff_eq.1 hw

/-- Every natural number below 30 is a sum of four squares. -/
theorem four_squares_lt_30 : ∀ n < 30, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n :=
  check4_sound (by decide +kernel)

#print axioms four_squares_lt_30
```

```bash
lake env lean scratch/FourSquares.lean
```

prints `'four_squares_lt_30' depends on axioms: [propext, Classical.choice, Quot.sound]`. The four parts are the
pattern of every certificate in this repository: **data** in one literal, a **checker** that only verifies (it never
searches), a **soundness** theorem proved for every possible table, and one **kernel run**. Change one entry of `w4`
and the kernel run fails with "Tactic `decide` proved that the proposition `check4 = true` is false".
`CertCheck/Examples.lean` adds symmetry reduction (`forall_distinct_of_sorted`).

## 2. Graph invariants from witness tables (GraphCert)

When the bounds meet without a solver (a clique as large as a colouring, a perfect matching, a homomorphism), tables
are enough. Save as `scratch/Octahedron.lean`:

```lean
import GraphCert.Witness

open GraphCert

/-- The octahedron: six vertices, every pair adjacent except `0 — 1`, `2 — 3` and `4 — 5`. -/
def E : List (ℕ × ℕ) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]

/-- A triangle and a 3-colouring give the chromatic number. -/
theorem octahedron_chromaticNumber : (ofEdges 6 E).chromaticNumber = 3 :=
  chromaticNumber_eq_of_cliqueOK (S := [0, 2, 4]) (col := [0, 0, 1, 1, 2, 2]) (by decide +kernel)
    (by decide +kernel)

/-- A table of partners gives a perfect matching. -/
theorem octahedron_perfectMatching : ∃ M : (ofEdges 6 E).Subgraph, M.IsPerfectMatching :=
  exists_perfectMatching_of_pmOK (mate := [2, 4, 0, 5, 1, 3]) (by decide +kernel)

/-- The colouring, read as a map to the triangle, is a homomorphism. -/
theorem octahedron_to_triangle : Nonempty (ofEdges 6 E →g ofEdges 3 [(0, 1), (1, 2), (0, 2)]) :=
  nonempty_hom_of_homOK (f := [0, 0, 1, 1, 2, 2]) (by decide +kernel)

#print axioms octahedron_chromaticNumber
```

```bash
lake env lean scratch/Octahedron.lean
```

The statements use Mathlib's `SimpleGraph.chromaticNumber`, `Subgraph.IsPerfectMatching` and `→g`; the tables are
the only data. For graphs defined in another way (as a Mathlib `SimpleGraph` on another vertex type), prove an
isomorphism with `GraphCert.isoOfBijective` (two `decide` checks) and move the result with
`SimpleGraph.chromaticNumber_congr`, `GraphCert.cliqueNum_congr` or `GraphCert.indepNum_congr`, as
`GraphCert/Examples/Petersen.lean` does for the Kneser graph K(5, 2).

## 3. A graph certificate from the SAT pipeline (GraphCert)

The 5-cycle needs three colours, but its largest clique has two vertices, so the lower bound needs a refutation:

```bash
python3 tools/graphcert/graphcert.py certify cycle:5 --what chi --name C5Chi --out scratch
lake env lean scratch/C5Chi.lean
```

`graphcert.py` prints a one-line record (value 3, the SHA-256 of the CNF and of the trimmed proof, cake_lpr's
verdict `s VERIFIED UNSAT`) and writes `scratch/C5Chi.lean`:

```lean
import GraphCert.ColorCnf

namespace GraphCert.Examples.C5Chi

def E : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
def col : List ℕ := [0, 1, 0, 2, 1]
def K : List ℕ := [0, 1]
noncomputable def steps : List Nat := KernelLrat.unpackC 5 400 35 stepsD   -- 7 steps, 15 hints

theorem col_ok : colOK 5 3 E col = true := by decide +kernel
theorem K_ok : cliqueOK 5 E K = true := by decide +kernel
theorem cert : SatGlue.checkL (colorCNF 5 2 E K) steps = true := by decide +kernel

theorem chromaticNumber_eq : (ofEdges 5 E).chromaticNumber = 3 :=
  chromaticNumber_eq_of_checkL col_ok cert K_ok (by decide)
```

(shortened here: the file also holds `stepsD`, the packed proof). The other invariants work the same way:

```bash
python3 tools/graphcert/graphcert.py certify petersen --what alpha --name PetersenAlpha --out scratch
python3 tools/graphcert/graphcert.py certify grotzsch --what omega --name GrotzschOmega --out scratch
python3 tools/graphcert/graphcert.py certify petersen --what nohom --target cycle:5 --name PetersenNoC5 --out scratch
```

Each writes a `.lean` file to check with `lake env lean scratch/NAME.lean`, plus the CNF, the trimmed proof and the
JSON record. These three are the certificates stored in `data/graphcert/`: with the solver versions named in the
[usage guide](usage.md#sat-solver-proof-trimmer-verified-checker), the CNFs, the trimmed proofs and the Lean files come
out byte for byte as stored (only the times and dates in the JSON records differ). Your own graph goes in a JSON
file:

```bash
echo '{"n": 7, "edges": [[0,1],[1,2],[2,3],[3,4],[4,5],[5,6],[6,0],[0,2],[3,5]]}' > scratch/mygraph.json
python3 tools/graphcert/graphcert.py info json:scratch/mygraph.json
python3 tools/graphcert/graphcert.py certify json:scratch/mygraph.json --what alpha --name MyGraphAlpha --out scratch
lake env lean scratch/MyGraphAlpha.lean
```

## 4. A SAT certificate for your own encoding (SatCert)

This rebuilds [`SatCert/Examples/Paley17.lean`](../SatCert/Examples/Paley17.lean) from nothing: the Paley graph on 17
vertices (vertices `a, b` adjacent when `a − b` is a nonzero square mod 17) has no four pairwise adjacent vertices.

**Encode.** The Lean side is `SatEncodings.familyCNF 17 4 compat []`: vertex `v` is selected by variable `v + 1`, one
clause per non-adjacent pair says that its two vertices are not both selected, and Sinz's counter says "at least 4
selected". `tools/sat/examples/mk_paley17.py` writes the same clauses in
the same order with the Python mirror `tools/sat/satenc.py`:

```bash
python3 tools/sat/examples/mk_paley17.py scratch/paley17.cnf
```

**Solve, trim, check.** CaDiCaL exits with status 20 ("unsatisfiable") and lrat-trim with 20 as well; both are
expected. cake_lpr must print `s VERIFIED UNSAT`.

```bash
cadical -q --lrat scratch/paley17.cnf scratch/paley17.lrat
lrat-trim -q scratch/paley17.cnf scratch/paley17.lrat scratch/paley17.trim.lrat
cake_lpr scratch/paley17.cnf scratch/paley17.trim.lrat
```

**Convert and replay.** `lrat2lean.py` writes the packed proof as Lean definitions (here 96 steps, 1,371 hints).
Put them between the definition of the CNF and the theorems:

```bash
cat > scratch/MyPaley.lean <<'EOF'
import SatCert.Glue

open SatEncodings

/-- Vertices `a, b < 17` are adjacent when `a - b` is a nonzero square mod 17. -/
def compat (a b : ℕ) : Bool := [1, 2, 4, 8, 9, 13, 15, 16].contains ((a + 17 - b) % 17)

/-- "Some 4 vertices are pairwise adjacent", as `tools/sat/examples/mk_paley17.py` writes it. -/
def F : List (List ℕ) := familyCNF 17 4 compat []

EOF
python3 tools/sat/lrat2lean.py scratch/paley17.cnf scratch/paley17.trim.lrat paleySteps >> scratch/MyPaley.lean
cat >> scratch/MyPaley.lean <<'EOF'

/-- The kernel replays the proof against `F`. -/
theorem cert : SatGlue.checkL F paleySteps = true := by decide +kernel

/-- No 4 vertices of the Paley graph on 17 vertices are pairwise adjacent. -/
theorem no_four_clique (S : Finset ℕ) (hS : ∀ v ∈ S, v < 17)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → compat a b = true) : S.card < 4 :=
  card_lt_of_unsat (SatGlue.checkL_sound F paleySteps cert) (by simp) S hS hc (by simp)

#print axioms no_four_clique
EOF
lake env lean scratch/MyPaley.lean
```

`SatGlue.checkL_sound` turns the kernel run into `Unsat F`, and the bridge theorem `card_lt_of_unsat` (proved once
for every `familyCNF`) turns that into the statement about sets of vertices. Nothing that ran outside Lean is
trusted: if `mk_paley17.py` had written different clauses, or the proof were wrong, `cert` would fail.

**Larger proofs: segments.** One kernel run should stay below about 30,000 hints. `--segments H` cuts the proof into
pieces of about `H` hints, each checked in its own declaration, and writes the theorem `NAME_unsat` that chains them:

```bash
cat > scratch/MyPaleySeg.lean <<'EOF'
import SatCert.GlueSeg

open SatEncodings

def compat (a b : ℕ) : Bool := [1, 2, 4, 8, 9, 13, 15, 16].contains ((a + 17 - b) % 17)

def F : List (List ℕ) := familyCNF 17 4 compat []

EOF
python3 tools/sat/lrat2lean.py scratch/paley17.cnf scratch/paley17.trim.lrat pz --segments 500 --cnf-name F >> scratch/MyPaleySeg.lean
lake env lean scratch/MyPaleySeg.lean
```

The file now ends with `theorem pz_unsat : SatEncodings.Unsat F`, proved from three segments
(`SatCert/Examples/Paley17Seg.lean` is this file with the bridge theorem added).

**Symmetry breaking.** The Paley graph has 136 automorphisms. `symcheck_cnf.py` finds the symmetries of the clauses
tagged `nonedge` (the tags are in `data/sat/paley17.cnf.fam`, one per clause), verifies each one, and appends one
lex-leader chain per generator; it needs nauty's `dreadnaut`:

```bash
python3 tools/sat/symcheck_cnf.py data/sat/paley17.cnf --families nonedge --primary 1-17 --counted 1-17 --emit-cnf scratch/paley17_sym.cnf --emit-json scratch/paley17_sym.json
cmp scratch/paley17_sym.cnf data/sat/paley17_sym.cnf && echo "same as the stored CNF"
```

The JSON report lists the generators and the proof obligations. In
[`SatCert/Examples/Paley17Sym.lean`](../SatCert/Examples/Paley17Sym.lean) Lean regenerates the chains itself
(`lexChains`), re-checks each generator (`symOK`, a permutation of the selectors) and decodes with
`card_lt_of_unsat_lex`, so the symmetry tool is not trusted either.

## 5. Polymorphisms and minor conditions (CspPoly)

**Non-existence.** `run_case.py` runs the whole pipeline for a case defined in `tools/csp/cases.py`:

```bash
python3 tools/csp/run_case.py k3_siggers4 --out scratch/k3s4
lake env lean scratch/k3s4/cert.lean
```

It prints the size of the full encoding (4,356 clauses), of each UNSAT core (9 clauses) and cake_lpr's verdict, and
writes `scratch/k3s4/cert.lean`: the template `T`, the condition `C`, the nine core reasons `rs`, the packed proof,
and `theorem main`, "no 4-ary polymorphism of `K3` satisfies Siggers' identity". It is
`CspPoly/Examples/K3Siggers4.lean` without its header comment. The kernel checks that each reason is valid
(`rs_valid`) and replays the proof against the clauses of those reasons (`rs_cert`); `CspPoly.not_solves` says that
any list of valid reasons may be used, so the core of 9 clauses stands for the encoding of 4,356. The largest case,
`c5k3_olsak`, has a full encoding of 3,062,740 clauses and took about six and a half minutes on a 2026
Apple-silicon desktop (`data/csp/c5k3_olsak/summary.json`).

**A quick look before certifying.** `conditions.py` answers "does `Pol(HOST)` satisfy the condition?" with a plain
SAT run and checks any model it finds; it is a search tool, not a certificate:

```bash
python3 tools/csp/conditions.py cond C2pp hm 4
python3 tools/csp/conditions.py cond C202 hm 4
```

The first prints `SAT … model check: OK`, the second `UNSAT` (the case `c202_hm4` of `run_case.py` certifies it).

**Existence.** For a satisfiable condition, `witness.py` prints operation tables, and `checkTab` checks them in the
kernel:

```bash
cat > scratch/MyHM4.lean <<'EOF'
import CspPoly.Basic

open CspPoly

/-- Starke's digraph `C₂^{++}` (vertices `a, b, 1, 2` numbered `0 … 3`) as a CSP template. -/
def T : Template := digraph 4 4 (fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)]))
  (fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)]))

/-- The Hagemann–Mitschke chain of length 4. -/
def C : Cond := hm 4

EOF
python3 tools/csp/witness.py C2pp hm 4 >> scratch/MyHM4.lean
cat >> scratch/MyHM4.lean <<'EOF'

/-- `Pol(C₂^{++})` satisfies HM(4): the tables are checked by the kernel. -/
theorem pol_satisfies_hm4 : ∃ G, Solves T C G :=
  exists_solves_of_checkTab T C tab (by decide +kernel)
EOF
lake env lean scratch/MyHM4.lean
```

A new non-existence case needs its Python template and condition in `tools/csp/cases.py` and the same definitions in
Lean (`T`, `C` and the statement of `main`); see the [tools reference](reference/tools.md#toolscsp-polymorphism-certificates).

## 6. Polynomial inequalities and PSD matrices (PSDCert)

These need the SOS Python packages (NumPy, SciPy, SymPy, python-flint, CVXPY, Clarabel).

**A stored specification.** `x⁴ + y⁴ + 2 ≥ 4xy` (AM–GM for `x⁴, y⁴, 1, 1`):

```bash
python3 tools/sos/sos.py tools/sos/examples/worked/amgm2.spec.json -o scratch/amgm2.cert.json
python3 tools/sos/certcheck.py scratch/amgm2.cert.json
python3 tools/sos/emit_lean.py scratch/amgm2.cert.json -o scratch/AmGm2.lean --name MyAmGm2
lake env lean scratch/AmGm2.lean
```

`sos.py` solves the SDP, finds that the margin is zero (the inequality is tight at `(1, 1)` and `(−1, −1)`), looks
for the zeros, restricts the Gram matrix to the face they define (facial reduction), rounds to rationals, projects
exactly and factors `Q = L·diag(d)·Lᵀ`. `certcheck.py` re-checks the JSON with Python fractions (`{"ok": true, …}`).
`emit_lean.py` writes the data, `cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel` and
`cert_nonneg (x y : ℝ) : 0 ≤ (x^4 + y^4 + 2 - 4*x*y)`. Lean may print three linter warnings about the last
`positivity`; they do not affect the proof.

**Your own inequality.** A specification names the variables, the polynomial and the degree of the certificate:

```bash
echo '{"vars": ["x", "y"], "p": "x^2 + x*y + y^2 - x - y + 1", "degree": 2}' > scratch/quadratic.spec.json
python3 tools/sos/sos.py scratch/quadratic.spec.json -o scratch/quadratic.cert.json
python3 tools/sos/emit_lean.py scratch/quadratic.cert.json -o scratch/Quadratic.lean --name Quadratic
lake env lean scratch/Quadratic.lean
```

The theorem is `Quadratic.cert_nonneg (x y : ℝ) : 0 ≤ (x^2 + x*y + y^2 - x - y + 1)`. For small certificates like
this one, `--route ring` writes a proof by `ring` and `positivity` that needs only Mathlib:

```bash
python3 tools/sos/emit_lean.py scratch/quadratic.cert.json -o scratch/QuadraticRing.lean --name QuadraticRing --route ring
lake env lean scratch/QuadraticRing.lean
```

Constraints go in `ineqs` (`g ≥ 0`) and `eqs` (`h = 0`), and a multiplier in `lhs_multiplier`; the specifications
in `tools/sos/examples/` show each field, and the docstring of `tools/sos/sos.py` describes them all.

**A positive definite matrix.**

```bash
echo '{"mode": "plain", "Q": [[2, -1, 0], [-1, 2, -1], [0, -1, 2]]}' > scratch/tridiag.spec.json
python3 tools/sos/psd.py scratch/tridiag.spec.json -o scratch/tridiag.cert.json
python3 tools/sos/emit_lean.py scratch/tridiag.cert.json -o scratch/Tridiag.lean --psd --name Tridiag
lake env lean scratch/Tridiag.lean
```

gives `Tridiag.cert_posDef : (toMat 3 cQ).PosDef`, Mathlib's `Matrix.PosDef`, from an exact LDLᵀ factorisation.
For large positive definite matrices, convert to a dyadic Cholesky factor first, which the kernel checks faster:

```bash
python3 tools/sos/choldd.py scratch/tridiag.cert.json -o scratch/tridiag_chol.cert.json
python3 tools/sos/emit_lean.py scratch/tridiag_chol.cert.json -o scratch/TridiagChol.lean --psd --name TridiagChol
lake env lean scratch/TridiagChol.lean
```

**A Lovász theta bound.** `psd.py` finds `t ≥ θ(C₅)` with a PSD certificate for `t·I − A`, and `--theta` takes the
graph's adjacency as a Lean term:

```bash
python3 tools/sos/psd.py tools/sos/examples/theta/theta_c5.spec.json -o scratch/theta_c5.cert.json
python3 tools/sos/emit_lean.py scratch/theta_c5.cert.json -o scratch/ThetaC5.lean --name MyThetaC5 --theta "fun a b => (a + 1) % 5 == b || (b + 1) % 5 == a"
lake env lean scratch/ThetaC5.lean
```

The theorem `MyThetaC5.indep_card_le` says that every independent set of the 5-cycle has at most `22361/10000`
vertices, hence at most 2; [`PSDCert/Examples/ThetaC5.lean`](../PSDCert/Examples/ThetaC5.lean) finishes that step and
restates it for Mathlib's `cycleGraph 5`.
