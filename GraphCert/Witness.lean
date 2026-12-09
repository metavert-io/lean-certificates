import GraphCert.Basic

/-!
# GraphCert.Witness: witness tables checked by the kernel

Each checker is one `Bool` function over natural numbers and lists (no `Fin`, `Finset` or `Fintype` decision
procedures), with one soundness theorem proved for every input. A certificate is used as
`theorem t : colOK n k E col = true := by decide +kernel`, then the soundness theorem gives the Mathlib
statement.

| checker | witness | gives |
|---|---|---|
| `colOK n k E col` | colour of each vertex | `(ofEdges n E).Colorable k`, `chromaticNumber ≤ k` |
| `cliqueOK n E S` | an increasing list of vertices | `IsNClique S.length`, `S.length ≤ cliqueNum`, `S.length ≤ chromaticNumber` |
| `indepOK n E S` | an increasing list of vertices | `IsNIndepSet S.length`, `S.length ≤ indepNum` |
| `homOK n m E F f` | image of each vertex | `Nonempty (ofEdges n E →g ofEdges m F)` |
| `pmOK n E mate` | partner of each vertex | a perfect matching |
-/

namespace GraphCert

open SimpleGraph

/-! ## Colourings -/

/-- `col` gives every vertex `v < n` a colour `< k`, different from the colour of each neighbour. Pairs of `E`
that are loops or leave `[0, n)` are skipped, as in `ofEdges`. -/
def colOK (n k : ℕ) (E : List (ℕ × ℕ)) (col : List ℕ) : Bool :=
  allBelow (fun v => decide (col.getD v 0 < k)) n &&
    E.all fun e => e.1 == e.2 || decide (n ≤ e.1) || decide (n ≤ e.2) || col.getD e.1 0 != col.getD e.2 0

theorem colOK_edge {n k : ℕ} {E : List (ℕ × ℕ)} {col : List ℕ} (h : colOK n k E col = true) {a b : ℕ}
    (he : (a, b) ∈ E) (hab : a ≠ b) (ha : a < n) (hb : b < n) : col.getD a 0 ≠ col.getD b 0 := by
  simp only [colOK, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ he
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with ((h1 | h1) | h1) | h1
  · exact absurd h1 hab
  · omega
  · omega
  · exact h1

theorem colOK_lt {n k : ℕ} {E : List (ℕ × ℕ)} {col : List ℕ} (h : colOK n k E col = true) {v : ℕ}
    (hv : v < n) : col.getD v 0 < k := by
  simp only [colOK, Bool.and_eq_true] at h
  have := (allBelow_iff _ _).1 h.1 v hv
  simpa using this

/-- The colouring given by an accepted table. -/
def coloringOf {n k : ℕ} {E : List (ℕ × ℕ)} {col : List ℕ} (h : colOK n k E col = true) :
    (ofEdges n E).Coloring (Fin k) :=
  Coloring.mk (fun v => ⟨col.getD v.val 0, colOK_lt h v.isLt⟩)
    (by
      intro a b hadj
      obtain ⟨hne, hab⟩ := hadj
      have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
      intro hc
      have hc' : col.getD a.val 0 = col.getD b.val 0 := congrArg Fin.val hc
      rcases (adjB_iff E _ _).1 hab with he | he
      · exact colOK_edge h he hne' a.isLt b.isLt hc'
      · exact colOK_edge h he hne'.symm b.isLt a.isLt hc'.symm)

@[simp] theorem coloringOf_apply {n k : ℕ} {E : List (ℕ × ℕ)} {col : List ℕ} (h : colOK n k E col = true)
    (v : Fin n) : (coloringOf h v).val = col.getD v.val 0 := rfl

/-- An accepted colouring table shows that the graph is `k`-colourable. -/
theorem colorable_of_colOK {n k : ℕ} {E : List (ℕ × ℕ)} {col : List ℕ} (h : colOK n k E col = true) :
    (ofEdges n E).Colorable k :=
  ⟨coloringOf h⟩

/-- An accepted colouring table with `k` colours bounds the chromatic number: `χ ≤ k`. -/
theorem chromaticNumber_le_of_colOK {n k : ℕ} {E : List (ℕ × ℕ)} {col : List ℕ}
    (h : colOK n k E col = true) : (ofEdges n E).chromaticNumber ≤ k :=
  (colorable_of_colOK h).chromaticNumber_le

/-! ## Cliques and independent sets -/

/-- `S` is an increasing list of vertices below `n`, any two adjacent. -/
def cliqueOK (n : ℕ) (E : List (ℕ × ℕ)) (S : List ℕ) : Bool :=
  sortedBelow n S && pairwiseB (adjB E) S

/-- `S` is an increasing list of vertices below `n`, no two adjacent. -/
def indepOK (n : ℕ) (E : List (ℕ × ℕ)) (S : List ℕ) : Bool :=
  sortedBelow n S && pairwiseB (fun a b => !adjB E a b) S

/-- What an accepted clique table says: distinct vertices below `n`, any two of them adjacent. -/
theorem cliqueOK_sound {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (h : cliqueOK n E S = true) :
    S.Nodup ∧ (∀ v ∈ S, v < n) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adjB E a b = true := by
  simp only [cliqueOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨sortedBelow_nodup h1, (sortedBelow_sound h1).2, ?_⟩
  have hp := pairwiseB_sound h2
  intro a ha b hb hab
  exact pairwise_forall_of_symm (fun x y (hxy : adjB E x y = true) => by rw [adjB_comm]; exact hxy) hp a ha b hb hab

/-- What an accepted independent-set table says: distinct vertices below `n`, no two of them adjacent. -/
theorem indepOK_sound {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (h : indepOK n E S = true) :
    S.Nodup ∧ (∀ v ∈ S, v < n) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adjB E a b = false := by
  simp only [indepOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨sortedBelow_nodup h1, (sortedBelow_sound h1).2, ?_⟩
  have hp := pairwiseB_sound h2
  intro a ha b hb hab
  have := pairwise_forall_of_symm (fun x y (hxy : (!adjB E x y) = true) => by rw [adjB_comm]; exact hxy) hp a ha b hb hab
  simpa using this

/-- An accepted clique table is a clique of the graph, of size `S.length`. -/
theorem isNClique_of_cliqueOK {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (h : cliqueOK n E S = true) :
    (ofEdges n E).IsNClique S.length (finsetOf n S) := by
  obtain ⟨hnd, hlt, hadj⟩ := cliqueOK_sound h
  rw [isNClique_iff]
  refine ⟨?_, card_finsetOf hnd hlt⟩
  intro x hx y hy hxy
  simp only [Finset.coe_filter, finsetOf, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  exact ⟨hxy, hadj _ hx _ hy (fun h => hxy (Fin.ext h))⟩

/-- An accepted independent-set table is an independent set of the graph, of size `S.length`. -/
theorem isNIndepSet_of_indepOK {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (h : indepOK n E S = true) :
    (ofEdges n E).IsNIndepSet S.length (finsetOf n S) := by
  obtain ⟨hnd, hlt, hadj⟩ := indepOK_sound h
  refine ⟨?_, card_finsetOf hnd hlt⟩
  intro x hx y hy hxy
  simp only [Finset.coe_filter, finsetOf, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
  rintro ⟨-, h2⟩
  rw [hadj _ hx _ hy (fun h => hxy (Fin.ext h))] at h2
  exact Bool.false_ne_true h2

/-- An accepted clique table bounds the clique number from below. -/
theorem le_cliqueNum_of_cliqueOK {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (h : cliqueOK n E S = true) :
    S.length ≤ (ofEdges n E).cliqueNum := by
  have hs := isNClique_of_cliqueOK h
  exact hs.2 ▸ hs.1.card_le_cliqueNum

/-- An accepted independent-set table bounds the independence number from below. -/
theorem le_indepNum_of_indepOK {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (h : indepOK n E S = true) :
    S.length ≤ (ofEdges n E).indepNum := by
  have hs := isNIndepSet_of_indepOK h
  exact hs.2 ▸ hs.1.card_le_indepNum

/-- An accepted clique table bounds the chromatic number from below. -/
theorem le_chromaticNumber_of_cliqueOK {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ}
    (h : cliqueOK n E S = true) : (S.length : ℕ∞) ≤ (ofEdges n E).chromaticNumber := by
  have hs := isNClique_of_cliqueOK h
  have := hs.1.card_le_chromaticNumber
  rw [hs.2] at this
  exact this

/-- A clique of more than `k` vertices rules out a `k`-colouring. -/
theorem not_colorable_of_cliqueOK {n k : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (h : cliqueOK n E S = true)
    (hk : k < S.length) : ¬ (ofEdges n E).Colorable k := by
  intro hc
  have hs := isNClique_of_cliqueOK h
  have := hs.1.card_le_of_colorable hc
  rw [hs.2] at this
  omega

/-- A clique table and a colouring table of the same size give the chromatic number. -/
theorem chromaticNumber_eq_of_cliqueOK {n : ℕ} {E : List (ℕ × ℕ)} {S col : List ℕ}
    (hS : cliqueOK n E S = true) (hc : colOK n S.length E col = true) :
    (ofEdges n E).chromaticNumber = S.length :=
  le_antisymm (chromaticNumber_le_of_colOK hc) (le_chromaticNumber_of_cliqueOK hS)

/-! ## Homomorphisms -/

/-- `f` maps every vertex `v < n` to a vertex `< m`, and every edge of `E` (with distinct endpoints below `n`) to
an edge of `F` with distinct endpoints. -/
def homOK (n m : ℕ) (E F : List (ℕ × ℕ)) (f : List ℕ) : Bool :=
  allBelow (fun v => decide (f.getD v 0 < m)) n &&
    E.all fun e => e.1 == e.2 || decide (n ≤ e.1) || decide (n ≤ e.2) ||
      (f.getD e.1 0 != f.getD e.2 0 && adjB F (f.getD e.1 0) (f.getD e.2 0))

theorem homOK_edge {n m : ℕ} {E F : List (ℕ × ℕ)} {f : List ℕ} (h : homOK n m E F f = true) {a b : ℕ}
    (he : (a, b) ∈ E) (hab : a ≠ b) (ha : a < n) (hb : b < n) :
    f.getD a 0 ≠ f.getD b 0 ∧ adjB F (f.getD a 0) (f.getD b 0) = true := by
  simp only [homOK, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ he
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  rcases this with ((h1 | h1) | h1) | h1
  · exact absurd h1 hab
  · omega
  · omega
  · exact h1

theorem homOK_lt {n m : ℕ} {E F : List (ℕ × ℕ)} {f : List ℕ} (h : homOK n m E F f = true) {v : ℕ}
    (hv : v < n) : f.getD v 0 < m := by
  simp only [homOK, Bool.and_eq_true] at h
  have := (allBelow_iff _ _).1 h.1 v hv
  simpa using this

/-- The homomorphism given by an accepted table. -/
def homOf {n m : ℕ} {E F : List (ℕ × ℕ)} {f : List ℕ} (h : homOK n m E F f = true) :
    ofEdges n E →g ofEdges m F where
  toFun v := ⟨f.getD v.val 0, homOK_lt h v.isLt⟩
  map_rel' := by
    intro a b hadj
    obtain ⟨hne, hab⟩ := hadj
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases (adjB_iff E _ _).1 hab with he | he
    · obtain ⟨h1, h2⟩ := homOK_edge h he hne' a.isLt b.isLt
      exact ⟨fun h => h1 (congrArg Fin.val h), h2⟩
    · obtain ⟨h1, h2⟩ := homOK_edge h he hne'.symm b.isLt a.isLt
      exact ⟨fun h => h1 (congrArg Fin.val h).symm, by rw [adjB_comm]; exact h2⟩

/-- An accepted table gives a graph homomorphism `ofEdges n E →g ofEdges m F`. -/
theorem nonempty_hom_of_homOK {n m : ℕ} {E F : List (ℕ × ℕ)} {f : List ℕ} (h : homOK n m E F f = true) :
    Nonempty (ofEdges n E →g ofEdges m F) :=
  ⟨homOf h⟩

/-! ## Perfect matchings -/

/-- `mate` pairs every vertex `v < n` with a neighbour `mate v ≠ v` below `n` whose own mate is `v`. -/
def pmOK (n : ℕ) (E : List (ℕ × ℕ)) (mate : List ℕ) : Bool :=
  allBelow (fun v => decide (mate.getD v 0 < n) && mate.getD v 0 != v && mate.getD (mate.getD v 0) 0 == v &&
    adjB E v (mate.getD v 0)) n

theorem pmOK_vertex {n : ℕ} {E : List (ℕ × ℕ)} {mate : List ℕ} (h : pmOK n E mate = true) {v : ℕ}
    (hv : v < n) : mate.getD v 0 < n ∧ mate.getD v 0 ≠ v ∧ mate.getD (mate.getD v 0) 0 = v ∧
      adjB E v (mate.getD v 0) = true := by
  have := (allBelow_iff _ _).1 h v hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- The perfect matching given by an accepted table. -/
def matchingOf {n : ℕ} {E : List (ℕ × ℕ)} {mate : List ℕ} (h : pmOK n E mate = true) :
    (ofEdges n E).Subgraph where
  verts := Set.univ
  Adj a b := mate.getD a.val 0 = b.val
  adj_sub := by
    intro a b hab
    obtain ⟨-, hne, -, hadj⟩ := pmOK_vertex h a.isLt
    refine ⟨fun h' => hne (by rw [hab, h']), ?_⟩
    rw [← hab]
    exact hadj
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun a b hab => by
    obtain ⟨-, -, hmm, -⟩ := pmOK_vertex h a.isLt
    have hab' : mate.getD a.val 0 = b.val := hab
    show mate.getD b.val 0 = a.val
    rw [← hab']
    exact hmm⟩

/-- The subgraph built from an accepted mate table is a perfect matching. -/
theorem isPerfectMatching_of_pmOK {n : ℕ} {E : List (ℕ × ℕ)} {mate : List ℕ} (h : pmOK n E mate = true) :
    (matchingOf h).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  obtain ⟨hlt, -, -, -⟩ := pmOK_vertex h v.isLt
  refine ⟨⟨mate.getD v.val 0, hlt⟩, rfl, ?_⟩
  intro w hw
  have hw' : mate.getD v.val 0 = w.val := hw
  exact Fin.ext hw'.symm

/-- **Existence of a perfect matching** from an accepted mate table. -/
theorem exists_perfectMatching_of_pmOK {n : ℕ} {E : List (ℕ × ℕ)} {mate : List ℕ}
    (h : pmOK n E mate = true) : ∃ M : (ofEdges n E).Subgraph, M.IsPerfectMatching :=
  ⟨matchingOf h, isPerfectMatching_of_pmOK h⟩

end GraphCert
