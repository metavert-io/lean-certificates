import Mathlib

/-!
# GraphCert.Basic: graphs given by edge lists

`ofEdges n E` is the simple graph on `Fin n` whose edges are the pairs of `E`, in either orientation. Loops and
pairs with an endpoint `≥ n` are ignored. Adjacency is the Boolean function `adjB E`, written with `List.any`
and `==` on `ℕ`, so the kernel evaluates it quickly inside `decide +kernel`.

Every certificate in GraphCert is about such a graph. Graphs defined in other ways reach these results through
an isomorphism: `isoOfBijective` builds one from a bijection that preserves adjacency (a finite check), and
`cliqueNum_congr`, `indepNum_congr` (here) and Mathlib's `chromaticNumber_congr`, `colorable_congr` move the
invariants across it.

Also here: `allBelow` (a bounded loop by structural recursion, the kernel-friendly way to check a property of
every vertex) and the list checks `sortedBelow` and `pairwiseB` used by the witness checkers.
-/

namespace GraphCert

open SimpleGraph Finset

/-! ## Bounded loops and list checks -/

/-- `allBelow p n = p 0 && … && p (n - 1)`, by structural recursion on `n`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · have hk' : k = n := by omega
        rw [hk']
        exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-- A strictly increasing list of numbers below `n`. -/
def sortedBelow (n : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => decide (a < n)
  | a :: b :: t => decide (a < b) && sortedBelow n (b :: t)

theorem sortedBelow_sound {n : ℕ} :
    ∀ {S : List ℕ}, sortedBelow n S = true → S.Pairwise (· < ·) ∧ ∀ v ∈ S, v < n
  | [], _ => by simp
  | [a], h => by simpa [sortedBelow] using h
  | a :: b :: t, h => by
    simp only [sortedBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, h'⟩ := h
    obtain ⟨hp, hlt⟩ := sortedBelow_sound h'
    have hb : ∀ x ∈ b :: t, b ≤ x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact le_of_lt (List.rel_of_pairwise_cons hp hx)
    refine ⟨List.Pairwise.cons (fun x hx => lt_of_lt_of_le hab (hb x hx)) hp, ?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact lt_trans hab (hlt b List.mem_cons_self)
    · exact hlt v hv

theorem sortedBelow_nodup {n : ℕ} {S : List ℕ} (h : sortedBelow n S = true) : S.Nodup :=
  (sortedBelow_sound h).1.imp (fun h => ne_of_lt h)

/-- Every entry of a list against every later entry. -/
def pairwiseB (r : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a :: t => t.all (r a) && pairwiseB r t

theorem pairwiseB_sound {r : ℕ → ℕ → Bool} :
    ∀ {S : List ℕ}, pairwiseB r S = true → S.Pairwise (fun a b => r a b = true)
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (pairwiseB_sound h.2)

/-- A pairwise relation that is symmetric holds between any two distinct entries. -/
theorem pairwise_forall_of_symm {R : ℕ → ℕ → Prop} (hR : ∀ x y, R x y → R y x) {S : List ℕ}
    (hp : S.Pairwise R) : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b := by
  induction hp with
  | nil => simp
  | @cons x l hx _ ih =>
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with h1 | h1
    · rcases List.mem_cons.1 hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [h1]; exact hx b h2
    · rcases List.mem_cons.1 hb with h2 | h2
      · rw [h2]; exact hR _ _ (hx a h1)
      · exact ih a h1 b h2 hab

/-! ## Graphs from edge lists -/

/-- `a` and `b` are joined by a pair of `E` (in either orientation). -/
def adjB (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- `adjB` is symmetric. -/
theorem adjB_comm (E : List (ℕ × ℕ)) (a b : ℕ) : adjB E a b = adjB E b a := by
  unfold adjB
  congr 1
  funext e
  rw [Bool.or_comm]

/-- `adjB E a b` holds exactly when `(a, b)` or `(b, a)` is in the list `E`. -/
theorem adjB_iff (E : List (ℕ × ℕ)) (a b : ℕ) : adjB E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by
  unfold adjB
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y⟩, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

/-- The simple graph on `Fin n` with edge list `E` (loops and out-of-range pairs ignored). -/
def ofEdges (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ adjB E a.val b.val = true
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [adjB_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in `ofEdges n E`: two distinct vertices joined by a pair of `E`. -/
@[simp] theorem ofEdges_adj {n : ℕ} {E : List (ℕ × ℕ)} {a b : Fin n} :
    (ofEdges n E).Adj a b ↔ a ≠ b ∧ adjB E a.val b.val = true := Iff.rfl

instance (n : ℕ) (E : List (ℕ × ℕ)) : DecidableRel (ofEdges n E).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ adjB E a.val b.val = true))

/-- An edge of the list with distinct endpoints below `n` is an edge of the graph. -/
theorem ofEdges_adj_of_mem {n : ℕ} {E : List (ℕ × ℕ)} {a b : ℕ} (he : (a, b) ∈ E) (hab : a ≠ b)
    (ha : a < n) (hb : b < n) : (ofEdges n E).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨fun h => hab (congrArg Fin.val h), (adjB_iff E a b).2 (Or.inl he)⟩

/-- Every edge of the graph comes from a pair of the list. -/
theorem mem_of_ofEdges_adj {n : ℕ} {E : List (ℕ × ℕ)} {a b : Fin n} (h : (ofEdges n E).Adj a b) :
    (a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E :=
  (adjB_iff E _ _).1 h.2

/-! ## Vertex sets given as lists -/

/-- The vertices of `Fin n` whose value is in `S`. -/
def finsetOf (n : ℕ) (S : List ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ S

@[simp] theorem mem_finsetOf {n : ℕ} {S : List ℕ} {v : Fin n} : v ∈ finsetOf n S ↔ v.val ∈ S := by
  simp [finsetOf]

/-- A list of distinct vertices below `n` gives a vertex set of the same size. -/
theorem card_finsetOf {n : ℕ} {S : List ℕ} (hnd : S.Nodup) (hlt : ∀ v ∈ S, v < n) :
    (finsetOf n S).card = S.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_bij (fun v _ => v.val)
  · intro v hv
    simpa using hv
  · intro a _ b _ h
    exact Fin.ext h
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact ⟨⟨x, hlt x hx⟩, by simpa using hx, rfl⟩

/-! ## Moving invariants along isomorphisms -/

section Transfer

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A bijection that preserves and reflects adjacency is an isomorphism. Both hypotheses are finite checks
when the vertex types are finite (`decide`). -/
noncomputable def isoOfBijective (f : V → W) (hf : Function.Bijective f)
    (hadj : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) : G ≃g H :=
  { Equiv.ofBijective f hf with map_rel_iff' := fun {a b} => hadj a b }

theorem isNClique_map_iso (e : G ≃g H) {k : ℕ} {s : Finset V} (hs : G.IsNClique k s) :
    H.IsNClique k (s.map e.toEquiv.toEmbedding) := by
  rw [isNClique_iff] at hs ⊢
  refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
  intro x hx y hy hxy
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hab : a ≠ b := fun h => hxy (by rw [h])
  have := hs.1 ha hb hab
  exact (e.map_adj_iff).2 this

theorem isNIndepSet_map_iso (e : G ≃g H) {k : ℕ} {s : Finset V} (hs : G.IsNIndepSet k s) :
    H.IsNIndepSet k (s.map e.toEquiv.toEmbedding) := by
  obtain ⟨hind, hcard⟩ := hs
  refine ⟨?_, by rw [Finset.card_map]; exact hcard⟩
  intro x hx y hy hxy
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hab : a ≠ b := fun h => hxy (by rw [h])
  have := hind ha hb hab
  exact fun h => this ((e.map_adj_iff).1 h)

/-- Isomorphic graphs have the same clique number. -/
theorem cliqueNum_congr (e : G ≃g H) : G.cliqueNum = H.cliqueNum := by
  unfold SimpleGraph.cliqueNum
  congr 1
  ext k
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, isNClique_map_iso e hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, isNClique_map_iso e.symm hs⟩

/-- Isomorphic graphs have the same independence number. -/
theorem indepNum_congr (e : G ≃g H) : G.indepNum = H.indepNum := by
  unfold SimpleGraph.indepNum
  congr 1
  ext k
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, isNIndepSet_map_iso e hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, isNIndepSet_map_iso e.symm hs⟩

/-- Isomorphic graphs have the same `k`-cliques: one is `k`-clique-free exactly when the other is. -/
theorem cliqueFree_congr (e : G ≃g H) {k : ℕ} : G.CliqueFree k ↔ H.CliqueFree k := by
  constructor
  · intro h s hs
    have := isNClique_map_iso e.symm hs
    exact h _ this
  · intro h s hs
    exact h _ (isNClique_map_iso e hs)

end Transfer

/-! ## Exact values from a lower and an upper bound -/

section Exact

variable {V : Type*} {G : SimpleGraph V}

/-- No `k`-clique bounds the clique number. -/
theorem cliqueNum_lt_of_cliqueFree {k : ℕ} (h : G.CliqueFree k) : G.cliqueNum < k := by
  by_contra hk
  push Not at hk
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show k ≤ s.card by rw [hs.2]; exact hk)
  exact h t ⟨hs.1.subset (by exact_mod_cast hts), htc⟩

/-- No independent set of size `k` bounds the independence number. -/
theorem indepNum_lt_of_indepSetFree {k : ℕ} (h : G.IndepSetFree k) : G.indepNum < k := by
  rw [← cliqueNum_compl]
  exact cliqueNum_lt_of_cliqueFree ((cliqueFree_compl G).2 h)

/-- A `k`-clique and no `(k + 1)`-clique: the clique number is `k`. -/
theorem cliqueNum_eq_of [Finite V] {k : ℕ} {s : Finset V} (hs : G.IsNClique k s) (h : G.CliqueFree (k + 1)) :
    G.cliqueNum = k := by
  have h1 : k ≤ G.cliqueNum := hs.2 ▸ hs.1.card_le_cliqueNum
  have h2 := cliqueNum_lt_of_cliqueFree h
  omega

/-- An independent set of size `k` and none of size `k + 1`: the independence number is `k`. -/
theorem indepNum_eq_of [Finite V] {k : ℕ} {s : Finset V} (hs : G.IsNIndepSet k s) (h : G.IndepSetFree (k + 1)) :
    G.indepNum = k := by
  have h1 : k ≤ G.indepNum := hs.2 ▸ hs.1.card_le_indepNum
  have h2 := indepNum_lt_of_indepSetFree h
  omega

end Exact

end GraphCert
