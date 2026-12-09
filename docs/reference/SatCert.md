# SatCert reference

`SatCert` turns an unsatisfiable CNF and an LRAT proof into a Lean theorem about mathematics. It has four modules:

| Module (namespace) | Role | Imports |
|---|---|---|
| `SatCert.KernelLrat` (`KernelLrat`) | the LRAT/RUP checker the kernel evaluates, with its soundness proof | Lean core only |
| `SatCert.Encodings` (`SatEncodings`) | CNF semantics; encoders with extension theorems (and completeness theorems for the counters, reachability and walks); bridges to `Finset.card` bounds; symmetry breaking | Mathlib |
| `SatCert.Glue` (`SatGlue`) | `checkL F steps`: replay an LRAT proof against a CNF `F` built in Lean | the two above |
| `SatCert.GlueSeg` (`SatGlue`) | the same for one proof split into segments | `SatCert.Glue` |

A certificate is used in three steps: build the CNF `F` in Lean with an encoder of `SatEncodings` (or your own),
prove `SatGlue.checkL F steps = true` by `decide +kernel` from the packed proof data that `tools/sat/lrat2lean.py`
writes, and turn `SatGlue.checkL_sound` (which gives `Unsat F`) into the statement with the encoder's bridge
theorem. [`SatCert/Examples/Paley17.lean`](../../SatCert/Examples/Paley17.lean) is the complete pattern.

**Conventions.** A literal is a natural number: `2 * v` is the variable `v`, `2 * v + 1` its negation (`pl v`,
`nl v`). A clause is a `List ℕ`, a CNF a `List (List ℕ)`, an assignment a function `ℕ → Bool`. DIMACS variables
start at 1, so variable 0 never occurs in a solver's file (`taut` uses it). Clause `j` of a CNF `F` (1-based) is the
clause with DIMACS number `j`: LRAT hints name clauses by position, so the order of the clauses matters, the order of
the literals inside a clause does not.

The checkers are `noncomputable` definitions meant for the kernel: run them with `decide +kernel`, not with `#eval`
or plain `decide`.

## SatCert.KernelLrat

An LRAT (RUP) checker written with recursors and the primitive `Nat` operations, which the kernel evaluates with
GMP. The clause database is a binary trie keyed by clause identifiers; the partial assignment of a RUP check is a
bitmask of the false literals. The file imports nothing beyond Lean's core library. It was first published with a
proof of Erdős Problem #609 for four colours ([metavert-io/erdos-609-f4](https://github.com/metavert-io/erdos-609-f4)).

| Declaration | What it is |
|---|---|
| `litVal τ l`, `ClauseSat τ c`, `compl l` | the value of a literal, a satisfied clause, the complementary literal (the same definitions as in `SatEncodings`) |
| `Tr`, `Tr.get`, `Tr.ins`, `AllSat τ t` | the clause database (a binary trie) and "every stored clause is satisfied" |
| `rup db hs F`, `rup_clause_sound` | unit propagation along the hints `hs`; a clause that passes the RUP check is implied by the database |
| `check core steps`, `check_sound` | the checker on explicit data: `core` lists clauses as `i, k, l₁ … l_k`, `steps` lists proof steps as `i, k, l₁ … l_k, m, h₁ … h_m`; if it accepts, no assignment satisfies every clause of `coreClauses core` |
| `checkG g core steps`, `checkG_sound` | the core clauses are produced by a Lean function `g` from codes |
| `checkI g core steps`, `checkI_sound` | implicit identifiers: the core clauses get `1, 2, …` and the steps continue from there, so the data carry no identifiers (a step is `k, l₁ … l_k, m, h₁ … h_m`) |
| `checkR g names core steps`, `checkR_sound`; `checkRS`, `checkRS_sound` | variables with structured names (sparse numbers) renamed to the solver's `1, 2, …` through a trie of `names`; `checkRS` builds its tries strictly, which avoids deep recursion in the kernel on large inputs |
| `unpackC w per n cs`, `unpackW w n x` | packed proof data: `cs` is a list of numbers, each holding `per` fields of `w` bits; `unpackC` returns the first `n` fields |
| `unpack n cs` | a fixed packing: 24-bit fields, 80 per number |

## SatCert.Encodings

Namespace `SatEncodings`. For every encoding there is an **extension theorem** (an assignment of the original
variables that meets the constraint extends to the auxiliary variables so that every clause holds; this is the
direction an UNSAT certificate needs). The counters, the reachability clauses and the bounded walks also have a
**completeness theorem** (any assignment satisfying the clauses meets the constraint); the families, the lex-leader
chains and the order-encoding literals have the extension direction only. Every theorem is proved for all inputs;
nothing in this file is evaluated by a tactic. The Python mirrors of the generators are in
[`tools/sat/satenc.py`](../../tools/sat/satenc.py).

### CNF semantics

| Declaration | What it is |
|---|---|
| `litVal`, `ClauseSat`, `CnfSat τ F`, `Unsat F` | literal values, satisfied clauses and CNFs; `Unsat F` says that no assignment satisfies `F` |
| `pl v`, `nl v`, `compl l`, `taut`, `ofInt z` | positive and negative literals, the complement, the always-true clause `x₀ ∨ ¬x₀`, a DIMACS integer as a literal |
| `VarsLe F N`, `cnfSat_congr`, `cnfSat_congr_on` | "every variable of `F` is at most `N`"; a CNF depends only on the values of its variables |
| `cnfSat_append`, `cnfSat_of_subset` | CNFs that are concatenations or sub-lists |
| `ELit` (`lit l`, `tt`, `ff`), `ESat`, `fold`, `build`; `build_sound`, `build_complete` | clauses with the constants TRUE and FALSE, written exactly as a Python CNF builder writes them (a clause with TRUE is dropped, FALSE literals vanish, tautologies and repeated literals are removed) |
| `cnt τ xs i` | the number of true literals among the first `i` entries of `xs` (`cnt_selectors` relates it to a `Finset.card`) |
| `extend valid lay val τ0` | the canonical extension of an assignment to auxiliary variables placed by an injective layout (used only in proofs) |

### Cardinality constraints

| Encoding | Generator | Extension / completeness |
|---|---|---|
| Sinz's sequential counter, rectangular registers `base + (i - 1) K + j` | `sinzAtMost ys K base`, `sinzAtLeast xs k base` | `sinzAtMost_extend`, `sinzAtMost_complete`, `sinzAtLeast_extend`, `sinzAtLeast_complete` |
| a one-directional at-least ("down") counter | `seqAtLeastDown xs k base` | `seqAtLeastDown_extend`, `seqAtLeastDown_complete` |
| pysat's `CardEnc` with `EncType.seqcounter`, clause for clause | `pysatAtMost xs r top`, `pysatAtLeast xs k top` | `pysatAtMost_extend`, `pysatAtMost_complete`, `pysatAtLeast_extend`, `pysatAtLeast_complete` |
| a totalizer (Bailleux and Boufkhad), nodes numbered as a heap | `totAtMost xs k base`, `totAtLeast xs k base` | `totAtMost_extend`, `totAtMost_complete`, `totAtLeast_extend`, `totAtLeast_complete` |

### Families of sets and the bridge to `Finset.card`

| Declaration | What it is |
|---|---|
| `selectors n` | the selector literals `x₁ … xₙ` (vertex `v` is selected by variable `v + 1`) |
| `nonEdgeClauses n compat`, `forbClauses forb` | `¬x_{a+1} ∨ ¬x_{b+1}` for every incompatible pair `a < b`; one clause per forbidden set |
| `familyCNF n k compat forb` | "at least `k` pairwise compatible vertices, none of the forbidden sets": the two lists above, then `sinzAtLeast (selectors n) k n` |
| `familyCNF_sat` | a family with the property gives a model of `familyCNF` |
| **`card_lt_of_unsat`** | if `familyCNF n k compat forb` is unsatisfiable, every set of vertices `< n` that is pairwise compatible and contains none of the forbidden sets has fewer than `k` elements |
| `familyCNFp`, `card_lt_of_unsat_p`; `familyCNFd`, `card_lt_of_unsat_d` | the same with pysat's counter or the down counter |
| **`card_lt_of_unsat_lex`** | the same with lex-leader symmetry-breaking chains appended, under kernel-checkable conditions on the symmetries (`symOK`, a permutation of the selectors) |

### Symmetry breaking

| Declaration | What it is |
|---|---|
| `permA img τ`, `mapLit img l` | the assignment `x ∘ π` for a map `img` from variables to literals, and the image of a literal |
| `symOK F img`, `cnfSat_permA` | a Boolean test that `img` maps every clause of `F` onto a superset of a clause of `F`; then `img` preserves models of `F` |
| `cnt_permA` | a map that permutes the counted literals preserves the count |
| `code τ vs`, **`exists_lexLeader`** | the bits of `τ` on `vs` as a number (first variable most significant); among the assignments with a property `P`, one of least code is lexicographically at most its image under every map that preserves `P` (coverage without counting orbits) |
| `lexChain vs img ebase`, `lexChains vs imgs ebase` | the clauses of `x|vs ≤_lex (x∘π)|vs`, with auxiliary variables from `ebase`, in the format of `tools/sat/symcheck_cnf.py`; one chain per generator |
| `lexChain_extend`, `lexChains_extend`, `lexChain_vars`, `lexChains_vars` | extension theorems and the variables the chains use |
| `of_orbit_reps`, `first_hit_split`, `forbidden_image` | a property checked on orbit representatives holds everywhere; orbit case splits from a checkable certificate; images of a set that is not realisable are forbidden |

### Graph-like encodings

| Declaration | What it is |
|---|---|
| `Active τ arcs x y`, `reachClauses arcs R u` | arcs `(x, y, g)` present when all guard literals `g` are true; clauses for "`R u v`: `v` is reachable from `u`" and "no cycle through `u`" |
| `reachClauses_extend`, `reachClauses_complete` | the reachability variables can be set when no cycle of present arcs passes through `u`; any model has no such cycle |
| `walkClauses arcs B u D`, `WalkLen τ arcs u m v` | clauses for "`B d v`: some walk of `1 … d` present arcs leads from `u` to `v`", `d ≤ D` |
| `walkClauses_extend`, `walkClauses_complete` | extension; in any model a walk of length `m ≤ D` forces `B m v` |
| `geLit D G e v`, `precLit O p q` | order-encoding literals `[ℓ_e ≥ v]` (a "ladder" for values in `[0, D)`) and `[p precedes q]` |
| `geLit_val`, `precLit_val`, `ladder_esat`, `trans_esat` | their canonical values, and the ladder and transitivity clauses hold canonically |

## SatCert.Glue

Namespace `SatGlue`. Runs `KernelLrat`'s machinery on a CNF that Lean generates.

| Declaration | What it is |
|---|---|
| `checkL F steps` | loads clause `j` of `F` under identifier `j` and runs the proof steps with implicit identifiers `|F| + 1, |F| + 2, …` (the form `lrat2lean.py` writes) |
| **`checkL_sound`** | `checkL F steps = true → SatEncodings.Unsat F` |
| `clauseSat_iff`, `loadLS`, `lenL` | the two clause semantics agree; strict loading of the clauses; length by the recursor |

## SatCert.GlueSeg

Namespace `SatGlue`. One proof split into segments, each its own declaration, so the kernel releases its memory in
between; `lrat2lean.py --segments H` writes the data and the theorems.

| Declaration | What it is |
|---|---|
| `checkSegL F lemIn steps start lemOut` | a middle segment: load `F` and the interface clauses `lemIn` (explicit `i, k, l₁ … l_k`), run the steps with identifiers from `start`, and check that the clauses `lemOut` are stored |
| `checkFinL F lemIn steps start` | the last segment: it derives the empty clause |
| **`checkSegL_sound`**, **`checkFinL_sound`** | an assignment satisfying `F` and `lemIn` satisfies `lemOut`; for the last segment, no assignment satisfies `F` and `lemIn` |
| `nil_sat` | the empty interface holds trivially (the input of the first segment) |
| `loadLem`, `runSeg`, `eqList`, `allStored` | the machinery, from the segmented Erdős #609 proof |

## Examples

| Module | What it shows |
|---|---|
| `SatCert.Examples.Paley17` | `cliqueFree4`: the Paley graph on 17 vertices has no 4-clique, from a 1,371-hint certificate for `familyCNF 17 4 compat []` and `card_lt_of_unsat`; `cert_bad` is a negative control |
| `SatCert.Examples.Paley17Sym` | `cliqueFree4'`: the same theorem from the CNF with lex-leader chains for three verified symmetries (`symOK`, `card_lt_of_unsat_lex`) |
| `SatCert.Examples.Paley17Seg` | `cap`: the same bound from the proof in three segments (`checkSegL`, `checkFinL`) |

The data are in [`data/sat/`](../../data/sat); [the worked examples](../examples.md) regenerate them.
