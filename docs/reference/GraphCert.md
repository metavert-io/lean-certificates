# GraphCert reference

`GraphCert` proves exact invariants of explicit finite graphs, stated with Mathlib's definitions
(`SimpleGraph.chromaticNumber`, `cliqueNum`, `indepNum`, `CliqueFree`, `Colorable`, `→g`,
`Subgraph.IsPerfectMatching`). A graph is given by its edge list. Each bound comes from one of two kinds of
certificate:

- a **witness table** (a colouring, a clique, an independent set, a homomorphism, a perfect matching, a Tutte
  barrier), checked by a `Bool` function with `decide +kernel`;
- an **LRAT refutation** of a CNF that Lean builds from the edge list with a verified encoder, replayed by the kernel
  through `SatGlue.checkL` (from `SatCert`).

An exact value combines both: for example a 4-colouring table (χ ≤ 4) and a refutation of "3-colourable" (χ > 3).

```
GraphCert.Basic ─► GraphCert.Witness ─► GraphCert.ColorCnf ─► GraphCert.HomCnf, GraphCert.IndepCnf, GraphCert.Barrier
                        SatCert.Glue ─────────┘
```

All declarations are in the namespace `GraphCert`.

## GraphCert.Basic

| Declaration | What it is |
|---|---|
| `adjB E a b`, `adjB_iff`, `adjB_comm` | `a` and `b` are joined by a pair of `E`, in either orientation (a Boolean test the kernel evaluates fast) |
| `ofEdges n E` | the simple graph on `Fin n` with edge list `E : List (ℕ × ℕ)`; loops and pairs with an endpoint `≥ n` are ignored |
| `ofEdges_adj`, `ofEdges_adj_of_mem`, `mem_of_ofEdges_adj` | adjacency in `ofEdges n E` in terms of the list |
| `finsetOf n S`, `card_finsetOf` | a vertex set of `Fin n` from a list of numbers |
| `allBelow`, `sortedBelow n S`, `pairwiseB r S` | bounded loops and list checks used by the witness checkers |
| `isoOfBijective f hf hadj` | a bijection that preserves and reflects adjacency is an isomorphism (both hypotheses are finite checks, `decide`) |
| `cliqueNum_congr`, `indepNum_congr`, `cliqueFree_congr` | move invariants along an isomorphism (Mathlib has `chromaticNumber_congr`), to state results for graphs defined in other ways |
| `cliqueNum_lt_of_cliqueFree`, `indepNum_lt_of_indepSetFree`, `cliqueNum_eq_of`, `indepNum_eq_of` | exact values from a set of size `k` and the absence of sets of size `k + 1` |

## GraphCert.Witness

One `Bool` checker per kind of witness, over natural numbers and lists, and its soundness theorems.

| Checker | Accepts | Soundness |
|---|---|---|
| `colOK n k E col` | `col` gives every vertex `v < n` a colour `< k` that differs from each neighbour's | `coloringOf`, `colorable_of_colOK`, `chromaticNumber_le_of_colOK` |
| `cliqueOK n E S` | `S` is an increasing list of vertices below `n`, any two adjacent | `cliqueOK_sound`, `isNClique_of_cliqueOK`, `le_cliqueNum_of_cliqueOK`, `le_chromaticNumber_of_cliqueOK`, `not_colorable_of_cliqueOK` |
| `indepOK n E S` | `S` is an increasing list of vertices below `n`, no two adjacent | `indepOK_sound`, `isNIndepSet_of_indepOK`, `le_indepNum_of_indepOK` |
| `homOK n m E F f` | `f` maps vertices below `n` to vertices below `m` and edges of `E` to edges of `F` | `homOf`, `nonempty_hom_of_homOK` |
| `pmOK n E mate` | `mate` pairs every vertex with a neighbour whose mate is the vertex | `matchingOf`, `isPerfectMatching_of_pmOK`, `exists_perfectMatching_of_pmOK` |

`chromaticNumber_eq_of_cliqueOK` gives the chromatic number from a clique table and a colouring table of the same
size, with no SAT solver at all (enough for graphs whose chromatic number equals their clique number).

## GraphCert.ColorCnf

| Declaration | What it is |
|---|---|
| `cellVar k v c`, `tableAssign f` | the variable `v * k + c + 1` of cell `(v, c)`; the assignment read from a table `f : Fin n → Fin k` |
| `colALO`, `colEdge`, `colPre`, `colorCNF n k E K` | the CNF "`ofEdges n E` has a `k`-colouring giving the `i`-th vertex of `K` colour `i`": at least one colour per vertex, no edge inside a colour class, the clique `K` precoloured |
| `colorCNF_sat` | a colouring with the precoloured clique satisfies `colorCNF` |
| `exists_coloring_pre` | **symmetry breaking, proved**: if the graph is `k`-colourable and `K` is a clique of at most `k` vertices, some `k`-colouring gives the `i`-th vertex of `K` colour `i` |
| `not_colorable_of_unsat`, `le_chromaticNumber_of_unsat` | an unsatisfiable `colorCNF n k E K` (with `cliqueOK n E K` and `K.length ≤ k`): no `k`-colouring, so `χ ≥ k + 1` |
| `chromaticNumber_eq_of_unsat`, **`chromaticNumber_eq_of_checkL`** | a `(k + 1)`-colouring table and an unsatisfiable `colorCNF n k E K` (or its LRAT certificate checked by `SatGlue.checkL`): `χ = k + 1` |

## GraphCert.HomCnf

| Declaration | What it is |
|---|---|
| `homCNF n m E F` (with `homALO`, `homEdge`, `badPair`) | the CNF "there is a homomorphism `ofEdges n E →g ofEdges m F`", one variable per (vertex, image) |
| `homCNF_sat` | a homomorphism satisfies `homCNF` through the table of its values |
| `isEmpty_hom_of_unsat`, **`isEmpty_hom_of_checkL`** | an unsatisfiable `homCNF` (or its replayed certificate): no homomorphism |

## GraphCert.IndepCnf

Independence and clique numbers through `SatEncodings.familyCNF` (Sinz's counter).

| Declaration | What it is |
|---|---|
| `indepCompat E a b` | two vertices may be together in an independent set when they are not adjacent |
| `indepSetFree_of_unsat`, `cliqueFree_of_unsat` | an unsatisfiable `familyCNF n k (indepCompat E) []` (or `familyCNF n k (adjB E) []`): no independent set (clique) of size `k` |
| `indepNum_eq_of_unsat`, **`indepNum_eq_of_checkL`** | an independent-set table of size `a` and an unsatisfiable CNF for `a + 1`: `α = a` |
| `cliqueNum_eq_of_unsat`, **`cliqueNum_eq_of_checkL`** | a clique table of size `w` and an unsatisfiable CNF for `w + 1`: `ω = w` |

## GraphCert.Barrier

Tutte barrier certificates. The certificate is a barrier `S` (an increasing list of vertices), a label for every
vertex outside `S` that is constant along every edge avoiding `S` (so each label class is a union of components of
`G − S`), and an increasing list `odd` of labels whose classes have an odd number of vertices, with
`S.length < odd.length`. No connectivity computation is needed.

| Declaration | What it is |
|---|---|
| `countBelow`, `sortedLt`, `classCount n S lab ℓ` | counting helpers; the vertices outside `S` with label `ℓ` |
| `barrierOK n E S lab odd` | the Boolean check of the certificate |
| `even_card_of_involution` | an involution without fixed points has a support of even size |
| **`not_perfectMatching_of_barrierOK`** | an accepted certificate: `ofEdges n E` has no perfect matching (the easy direction of Tutte's theorem) |

## Examples and controls

| Module | Theorems |
|---|---|
| `GraphCert.Examples.Petersen` | `chromaticNumber_eq` (χ = 3), `indepNum_eq` (α = 4), `no_hom_C5` (no homomorphism to C₅), `kneser_chromaticNumber`, `kneser_indepNum` (the same for the Kneser graph K(5, 2), through `isoOfBijective`) |
| `GraphCert.Examples.Grotzsch` | `chromaticNumber_eq` (χ = 4), `not_colorable_three`, `cliqueNum_eq` (ω = 2), `cliqueFree_three` (triangle-free) |
| `GraphCert.Examples.NoMatching` | `no_perfectMatching` (a 16-vertex cubic graph with bridges), `claw_no_perfectMatching`, and a rejected fake barrier for the Petersen graph |
| `GraphCert.Test.Controls` | negative controls: bad colourings, cliques, independent sets, homomorphisms and matchings, and accepted LRAT proofs replayed against satisfiable CNFs, all evaluate to `false` |

`GraphCert/Examples/{Petersen,Grotzsch}.lean` are assembled by `tools/graphcert/mkexamples.py` from the certificates in
[`data/graphcert/`](../../data/graphcert) and the templates in `tools/graphcert/templates/`; edit the templates, not
the generated files. `data/graphcert/Chvatal.lean` is one more certificate, written by `graphcert.py certify` and
checked by CI with `lake env lean`.
