import GraphCert.ColorCnf

/-!
# GraphCert.Barrier: certificates that a graph has no perfect matching

A Tutte barrier, checked by the kernel. The certificate is

* `S`: an increasing list of vertices (the barrier);
* `lab`: a label for every vertex outside `S`, constant along every edge that avoids `S` (so each label class is a
  union of components of `G - S`);
* `odd`: an increasing list of labels whose classes have an odd number of vertices,

with `S.length < odd.length`. `not_perfectMatching_of_barrierOK`: then `ofEdges n E` has no perfect matching (the
easy direction of Tutte's theorem: each odd class sends a matching edge into `S`, to distinct vertices of `S`).
The checker needs no connectivity computation: classes only have to be unions of components.
-/

namespace GraphCert

open SimpleGraph

/-! ## Counting and sorting -/

/-- The number of `v < n` with `p v`. -/
def countBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBelow p n + if p n then 1 else 0

theorem countBelow_eq_range (p : ℕ → Bool) (n : ℕ) :
    countBelow p n = ((Finset.range n).filter fun v => p v = true).card := by
  induction n with
  | zero => simp [countBelow]
  | succ n ih =>
    rw [countBelow, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p n = true
    · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg hp, if_neg hp, Nat.add_zero]

theorem countBelow_eq (p : ℕ → Bool) (n : ℕ) :
    countBelow p n = (Finset.univ.filter fun v : Fin n => p v.val = true).card := by
  rw [countBelow_eq_range]
  symm
  apply Finset.card_bij (fun v _ => v.val)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [hv]
  · intro a _ b _ h
    exact Fin.ext h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩

/-- A strictly increasing list. -/
def sortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && sortedLt (b :: t)

theorem sortedLt_nodup : ∀ {L : List ℕ}, sortedLt L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: t, h => by
    simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedLt_nodup h.2
    have hlt : ∀ x ∈ b :: t, a < x := by
      have key : ∀ {L : List ℕ} {c : ℕ}, sortedLt (c :: L) = true → ∀ x ∈ c :: L, c ≤ x := by
        intro L
        induction L with
        | nil => intro c _ x hx; simp at hx; omega
        | cons d L ihL =>
          intro c hc x hx
          simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases List.mem_cons.1 hx with h1 | h1
          · omega
          · have := ihL hc.2 x h1
            omega
      intro x hx
      have := key h.2 x hx
      omega
    exact List.nodup_cons.2 ⟨fun hm => lt_irrefl a (hlt a hm), ih⟩

/-! ## Involutions without fixed points have even support -/

/-- A map of a finite set to itself that is an involution without fixed points pairs up its elements, so the set
has an even number of elements. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) → Even s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro h1 h2 h3
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ s := h1 x hx
      have hne : f x ≠ x := h3 x hx
      set t := (s.erase x).erase (f x) with ht
      have hfx' : f x ∈ s.erase x := Finset.mem_erase.2 ⟨hne, hfx⟩
      have hcard : t.card + 2 = s.card := by
        rw [ht, Finset.card_erase_of_mem hfx', Finset.card_erase_of_mem hx]
        have : 2 ≤ s.card := by
          have : ({x, f x} : Finset α) ⊆ s := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact hx
            · exact hfx
          have h2' := Finset.card_le_card this
          rw [Finset.card_pair hne.symm] at h2'
          exact h2'
        omega
      have hsub : t ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun h => ?_⟩
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
        · have := congrArg Finset.card h
          omega
      have hmem : ∀ y, y ∈ t ↔ y ∈ s ∧ y ≠ x ∧ y ≠ f x := by
        intro y
        rw [ht, Finset.mem_erase, Finset.mem_erase]
        tauto
      have ht1 : ∀ y ∈ t, f y ∈ t := by
        intro y hy
        obtain ⟨hys, hyx, hyfx⟩ := (hmem y).1 hy
        refine (hmem (f y)).2 ⟨h1 y hys, fun h => hyfx ?_, fun h => hyx ?_⟩
        · rw [← h, h2 y hys]
        · rw [← h2 y hys, h, h2 x hx]
      have := ih t hsub ht1 (fun y hy => h2 y ((hmem y).1 hy).1) (fun y hy => h3 y ((hmem y).1 hy).1)
      rw [← hcard]
      exact this.add even_two

/-! ## The certificate -/

/-- The vertices `v < n` outside `S` with label `ℓ`. -/
def classCount (n : ℕ) (S lab : List ℕ) (ℓ : ℕ) : ℕ :=
  countBelow (fun v => !S.contains v && lab.getD v 0 == ℓ) n

/-- A Tutte barrier certificate (see the module docstring). -/
def barrierOK (n : ℕ) (E : List (ℕ × ℕ)) (S lab odd : List ℕ) : Bool :=
  sortedBelow n S && sortedLt odd && decide (S.length < odd.length) &&
    (goodEdges n E).all (fun e => S.contains e.1 || S.contains e.2 || lab.getD e.1 0 == lab.getD e.2 0) &&
    odd.all (fun ℓ => classCount n S lab ℓ % 2 == 1)

/-- **Soundness of the barrier check.** If `barrierOK n E S lab odd` accepts, the graph `ofEdges n E` has no
perfect matching. -/
theorem not_perfectMatching_of_barrierOK {n : ℕ} {E : List (ℕ × ℕ)} {S lab odd : List ℕ}
    (h : barrierOK n E S lab odd = true) : ¬ ∃ M : (ofEdges n E).Subgraph, M.IsPerfectMatching := by
  classical
  simp only [barrierOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hS, hodd⟩, hlen⟩, hedge⟩, hcnt⟩ := h
  have hSnd := sortedBelow_nodup hS
  have hoddnd := sortedLt_nodup hodd
  rintro ⟨M, hM⟩
  rw [Subgraph.isPerfectMatching_iff] at hM
  choose mate hmate huniq using hM
  have hadjG : ∀ v, (ofEdges n E).Adj v (mate v) := fun v => M.adj_sub (hmate v)
  have hinv' : ∀ v, mate (mate v) = v := by
    intro v
    have h1 : M.Adj v (mate v) := hmate v
    exact (huniq (mate v) v h1.symm).symm
  -- labels agree along matching edges that avoid `S`
  have hlab : ∀ v : Fin n, v.val ∉ S → (mate v).val ∉ S → lab.getD (mate v).val 0 = lab.getD v.val 0 := by
    intro v hv hw
    obtain ⟨hne, hab⟩ := hadjG v
    have hne' : v.val ≠ (mate v).val := fun h' => hne (Fin.ext h')
    rcases (adjB_iff E _ _).1 hab with he | he
    · have := hedge _ (mem_goodEdges.2 ⟨he, hne', v.isLt, (mate v).isLt⟩)
      simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this
      rcases this with (h1 | h1) | h1
      · exact absurd h1 hv
      · exact absurd h1 hw
      · exact h1.symm
    · have := hedge _ (mem_goodEdges.2 ⟨he, fun h' => hne' h'.symm, (mate v).isLt, v.isLt⟩)
      simp only [Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at this
      rcases this with (h1 | h1) | h1
      · exact absurd h1 hw
      · exact absurd h1 hv
      · exact h1
  -- every odd class sends a matching edge into `S`
  have hexit : ∀ ℓ ∈ odd, ∃ v : Fin n, v.val ∉ S ∧ lab.getD v.val 0 = ℓ ∧ (mate v).val ∈ S := by
    intro ℓ hℓ
    by_contra hno
    push Not at hno
    let C : Finset (Fin n) := Finset.univ.filter fun v => v.val ∉ S ∧ lab.getD v.val 0 = ℓ
    have hC : C.card = classCount n S lab ℓ := by
      unfold classCount
      rw [countBelow_eq]
      congr 1
      ext v
      simp [C]
    have heven : Even C.card := by
      refine even_card_of_involution mate C ?_ (fun x _ => hinv' x) ?_
      · intro x hx
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hw : (mate x).val ∉ S := fun hw => hno x hx.1 hx.2 hw
        exact ⟨hw, by rw [hlab x hx.1 hw]; exact hx.2⟩
      · intro x _ hx
        exact (hadjG x).1 hx.symm
    have := hcnt ℓ hℓ
    simp only [beq_iff_eq] at this
    rw [← hC] at this
    obtain ⟨r, hr⟩ := heven
    omega
  have : Nonempty (Fin n) := by
    obtain ⟨ℓ0, hℓ0⟩ := List.exists_mem_of_length_pos (by omega : 0 < odd.length)
    obtain ⟨v, -⟩ := hexit ℓ0 hℓ0
    exact ⟨v⟩
  choose! rep hrep using hexit
  -- distinct odd labels give distinct barrier vertices
  have hinj : Set.InjOn (fun ℓ => (mate (rep ℓ)).val) {ℓ | ℓ ∈ odd} := by
    intro ℓ hℓ ℓ' hℓ' heq
    obtain ⟨-, hl, -⟩ := hrep ℓ hℓ
    obtain ⟨-, hl', -⟩ := hrep ℓ' hℓ'
    have : mate (rep ℓ) = mate (rep ℓ') := Fin.ext heq
    have := congrArg mate this
    rw [hinv', hinv'] at this
    rw [← hl, ← hl', this]
  have hmaps : ∀ ℓ ∈ odd.toFinset, (mate (rep ℓ)).val ∈ S.toFinset := by
    intro ℓ hℓ
    rw [List.mem_toFinset] at hℓ ⊢
    exact (hrep ℓ hℓ).2.2
  have hle := Finset.card_le_card_of_injOn (fun ℓ => (mate (rep ℓ)).val) hmaps
    (fun a ha b hb hab => hinj (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) hab)
  rw [List.toFinset_card_of_nodup hoddnd, List.toFinset_card_of_nodup hSnd] at hle
  omega

end GraphCert
