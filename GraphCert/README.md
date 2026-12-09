# GraphCert

Kernel-checked certificates for graph invariants in Lean 4 and Mathlib: chromatic number, clique number,
independence number, homomorphisms and perfect matchings of explicit finite graphs. Upper and lower bounds come
from witness tables (checked by `decide +kernel`) or from SAT refutations (LRAT proofs replayed by the kernel against
a CNF that Lean generates itself, through an encoder proved sound once for every graph). Results are stated with
Mathlib's own definitions (`SimpleGraph.chromaticNumber`, `cliqueNum`, `indepNum`, `CliqueFree`, `Colorable`,
`→g`, `Subgraph.IsPerfectMatching`) and use only the standard axioms.

```lean
-- the Grötzsch graph (Mycielskian of C5) needs 4 colours
theorem chromaticNumber_eq : grotzsch.chromaticNumber = 4 :=
  chromaticNumber_eq_of_checkL col4_ok chi_cert edge01_ok (by decide)
```
where `col4_ok : colOK 11 4 E col4 = true` (a 4-colouring) and
`chi_cert : SatGlue.checkL (colorCNF 11 3 E [0, 1]) chiSteps = true` (a 90-hint LRAT refutation of 3-colourings
with the edge `0 — 1` precoloured) are both `by decide +kernel` (`GraphCert/Examples/Grotzsch.lean`).

## What is in it

| module | gives |
|---|---|
| `GraphCert.Basic` | `ofEdges n E : SimpleGraph (Fin n)` from an edge list (kernel-fast adjacency `adjB`); `isoOfBijective`; `cliqueNum_congr`, `indepNum_congr`, `cliqueFree_congr` (with Mathlib's `chromaticNumber_congr`) to move results to graphs defined in other ways; exact values from a set and a `CliqueFree`/`IndepSetFree` bound |
| `GraphCert.Witness` | checkers with soundness theorems: `colOK` (→ `Colorable k`, `chromaticNumber ≤ k`), `cliqueOK` (→ `IsNClique`, `≤ cliqueNum`, `≤ chromaticNumber`, `¬ Colorable`), `indepOK` (→ `IsNIndepSet`, `≤ indepNum`), `homOK` (→ a homomorphism), `pmOK` (→ a perfect matching); `chromaticNumber_eq_of_cliqueOK` |
| `GraphCert.ColorCnf` | `colorCNF n k E K` (one variable per vertex and colour; at-least-one, edge conflicts, the clique `K` precoloured); `exists_coloring_pre` (the symmetry breaking, proved); `not_colorable_of_unsat`, `chromaticNumber_eq_of_unsat`, `chromaticNumber_eq_of_checkL` |
| `GraphCert.HomCnf` | `homCNF n m E F`; `isEmpty_hom_of_unsat`, `isEmpty_hom_of_checkL` (no homomorphism) |
| `GraphCert.IndepCnf` | independence and clique numbers through `SatEncodings.familyCNF` (Sinz's counter): `indepSetFree_of_unsat`, `cliqueFree_of_unsat`, `indepNum_eq_of_checkL`, `cliqueNum_eq_of_checkL` |
| `GraphCert.Barrier` | Tutte barrier certificates: `barrierOK n E S lab odd` (a barrier `S`, labels constant along edges outside `S`, more odd label classes than `|S|`) → `not_perfectMatching_of_barrierOK` |
| `GraphCert.Examples.Petersen` | χ = 3, α = 4, no homomorphism to C5; the same χ and α for the Kneser graph K(5, 2) through an isomorphism checked by `decide` |
| `GraphCert.Examples.Grotzsch` | χ = 4 (certified UNSAT 3-colouring), clique number 2, triangle-free |
| `GraphCert.Examples.NoMatching` | a 16-vertex cubic graph and the claw have no perfect matching (barrier certificates) |
| `GraphCert.Test.Controls` | negative controls: bad tables, and accepted proofs replayed against satisfiable CNFs, all evaluate to `false` |

The SAT side (`SatCert`) is shared with the other libraries of this repository.

## Making a certificate

`tools/graphcert/graphcert.py` mirrors the Lean generators clause for clause and runs the pipeline. It needs the
`python-sat` package and three programs, CaDiCaL, lrat-trim and cake_lpr
([docs/usage.md](../docs/usage.md#external-tools) shows how to set them up):

```
python3 tools/graphcert/graphcert.py certify grotzsch --what chi --name Grotzsch --out scratch
python3 tools/graphcert/graphcert.py certify petersen --what alpha --name PetersenAlpha --out scratch
python3 tools/graphcert/graphcert.py certify petersen --what nohom --target cycle:5 --name PetersenNoC5 --out scratch
lake env lean scratch/Grotzsch.lean
```

It finds the value and a witness (PySAT), writes the CNF of the next case, refutes it with CaDiCaL (`--lrat`),
trims the proof with lrat-trim, checks it with cake_lpr (the run stops unless cake_lpr prints
`s VERIFIED UNSAT`), packs the proof with `tools/sat/lrat2lean.py` and writes a Lean file plus a JSON record with
SHA-256 of the CNF and the proof. Graphs: `petersen`, `grotzsch`, `chvatal`, `cycle:N`, `complete:N`, `mycielski:G`,
`kneser:N:K`, `paley:Q`, or `json:FILE` (`{"n": N, "edges": [[a, b], ...]}`). Lower-level commands write the CNFs
alone (`color-cnf`, `hom-cnf`, `indep-cnf`, `clique-cnf`). `tools/graphcert/mkexamples.py` assembles
`GraphCert/Examples/{Petersen,Grotzsch}.lean` from the records in `data/graphcert`.

None of the external tools is trusted. The kernel replays the proof against the CNF that Lean builds from the
edge list; a CNF written by a buggy mirror only makes the replay fail.

## Costs and limits (measured on an Apple-silicon Mac)

- Each module compiles in 5–30 s, mostly Mathlib's import; peak memory is about 5.5 GB.
- Kernel replay costs about 1 ms and 0.2 MB per LRAT hint, plus about 0.3 ms per CNF clause. In this repository:
  Petersen χ = 3 (15 hints), Petersen α = 4 (91), Petersen ↛ C5 (538), Grötzsch χ = 4 (90), Grötzsch ω = 2 (278),
  Chvátal χ = 4 (114, in `data/graphcert`). Single declarations stay comfortable below about 30,000 hints; larger
  proofs need segmenting (`SatCert.GlueSeg`) or a smaller proof (symmetry breaking, a better encoding).
- Only RUP proofs (CaDiCaL's `--lrat` output); no RAT steps.
- `colorCNF`'s symmetry breaking fixes the colours of one clique; graph automorphisms are not used by the colouring
  encoder. The independence-number encoder can use the lex-leader chains of `SatCert.Encodings`
  (`card_lt_of_unsat_lex`), not yet wrapped here.
- Matchings: perfect matchings (witness) and their non-existence (Tutte barrier); no maximum-matching size bounds yet.

Prior art and credits are in the main [README](../README.md#prior-art-and-credit).
The full list of declarations, module by module, is in
[docs/reference/GraphCert.md](../docs/reference/GraphCert.md); worked examples are in [docs/examples.md](../docs/examples.md).
