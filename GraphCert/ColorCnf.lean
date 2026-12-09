import GraphCert.Witness
import SatCert.Glue

/-!
# GraphCert.ColorCnf: a verified CNF encoder for colourings

`colorCNF n k E K` says "`ofEdges n E` has a `k`-colouring in which the `i`-th vertex of `K` gets colour `i`".
Variable `cellVar k v c = v k + c + 1` means "vertex `v` has colour `c`" (DIMACS numbering from 1). Clauses, in
this order (the Python mirror `tools/graphcert/graphcert.py color-cnf` writes the same list):

1. `colALO`: for each vertex `v < n`, the clause `x(v,0) ∨ … ∨ x(v,k-1)`;
2. `colEdge`: for each edge of `E` with distinct ends below `n` (in list order) and each colour `c < k`,
   `¬x(a,c) ∨ ¬x(b,c)`;
3. `colPre`: for each `i < K.length`, the unit clause `x(K[i], i)` (symmetry breaking).

Soundness (`not_colorable_of_unsat`): if the CNF is unsatisfiable and `K` is a clique of at most `k` vertices
(`cliqueOK`), the graph has no `k`-colouring. The symmetry breaking is proved, not assumed: any `k`-colouring
can be permuted so that the clique gets colours `0, 1, …` (`exists_coloring_pre`, by `Equiv.extendSubtype`).
At-most-one clauses are not needed for soundness and are not generated.

`chromaticNumber_eq_of_unsat` combines a colouring table (`colOK`) with an unsatisfiable `colorCNF` into the
exact chromatic number. The unsatisfiability comes from an LRAT proof replayed by the kernel:
`SatGlue.checkL (colorCNF n k E K) steps = true := by decide +kernel`, then `SatGlue.checkL_sound`.
-/

namespace GraphCert

open SimpleGraph SatEncodings

/-! ## Variable layout -/

/-- The variable of cell `(v, c)` in a table with `k` columns: `v * k + c + 1`. -/
def cellVar (k v c : ℕ) : ℕ := v * k + c + 1

theorem cellVar_div {k v c : ℕ} (hc : c < k) : (cellVar k v c - 1) / k = v := by
  unfold cellVar
  have hk : 0 < k := by omega
  rw [show v * k + c + 1 - 1 = c + k * v by rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ hk,
    Nat.div_eq_of_lt hc, Nat.zero_add]

theorem cellVar_mod {k v c : ℕ} (hc : c < k) : (cellVar k v c - 1) % k = c := by
  unfold cellVar
  rw [show v * k + c + 1 - 1 = c + k * v by rw [Nat.mul_comm]; omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hc]

/-- The assignment that reads a table `f : Fin n → Fin k`: cell `(v, c)` is true when `f v = c`. -/
def tableAssign {n k : ℕ} (f : Fin n → Fin k) (x : ℕ) : Bool :=
  if h : (x - 1) / k < n then decide ((f ⟨(x - 1) / k, h⟩).val = (x - 1) % k) else false

theorem tableAssign_cell {n k : ℕ} (f : Fin n → Fin k) {v c : ℕ} (hv : v < n) (hc : c < k) :
    tableAssign f (cellVar k v c) = decide ((f ⟨v, hv⟩).val = c) := by
  unfold tableAssign
  have h1 := cellVar_div (v := v) hc
  have h2 := cellVar_mod (v := v) hc
  rw [dif_pos (by rw [h1]; exact hv)]
  simp only [h1, h2]

/-- The edges `ofEdges n E` uses (distinct ends, both below `n`), in list order. -/
def goodEdges (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.filter fun e => e.1 != e.2 && decide (e.1 < n) && decide (e.2 < n)

theorem mem_goodEdges {n : ℕ} {E : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ goodEdges n E ↔ e ∈ E ∧ e.1 ≠ e.2 ∧ e.1 < n ∧ e.2 < n := by
  simp [goodEdges, and_assoc]

/-! ## The encoder -/

/-- At least one colour per vertex. -/
def colALO (n k : ℕ) : List (List ℕ) :=
  (List.range n).map fun v => (List.range k).map fun c => pl (cellVar k v c)

/-- The ends of each edge do not share colour `c`, for every colour `c`. -/
def colEdge (n k : ℕ) (E : List (ℕ × ℕ)) : List (List ℕ) :=
  (goodEdges n E).flatMap fun e => (List.range k).map fun c => [nl (cellVar k e.1 c), nl (cellVar k e.2 c)]

/-- Symmetry breaking: the `i`-th vertex of `K` has colour `i`. -/
def colPre (k : ℕ) (K : List ℕ) : List (List ℕ) :=
  (List.range K.length).map fun i => [pl (cellVar k (K.getD i 0) i)]

/-- "`ofEdges n E` has a `k`-colouring giving the `i`-th vertex of `K` colour `i`". -/
def colorCNF (n k : ℕ) (E : List (ℕ × ℕ)) (K : List ℕ) : List (List ℕ) :=
  colALO n k ++ colEdge n k E ++ colPre k K

/-! ## Soundness -/

/-- A colouring that gives the `i`-th vertex of `K` colour `i` satisfies `colorCNF`. -/
theorem colorCNF_sat {n k : ℕ} {E : List (ℕ × ℕ)} {K : List ℕ} (C : (ofEdges n E).Coloring (Fin k))
    (hK : ∀ i < K.length, ∃ hv : K.getD i 0 < n, (C ⟨K.getD i 0, hv⟩).val = i) (hlen : K.length ≤ k) :
    CnfSat (tableAssign C) (colorCNF n k E K) := by
  unfold colorCNF
  rw [cnfSat_append, cnfSat_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro cl hcl
    simp only [colALO, List.mem_map, List.mem_range] at hcl
    obtain ⟨v, hv, rfl⟩ := hcl
    refine ⟨pl (cellVar k v (C ⟨v, hv⟩).val), List.mem_map.2 ⟨_, List.mem_range.2 (C ⟨v, hv⟩).isLt, rfl⟩, ?_⟩
    rw [litVal_pl, tableAssign_cell C hv (C ⟨v, hv⟩).isLt]
    simp
  · intro cl hcl
    simp only [colEdge, List.mem_flatMap, List.mem_map, List.mem_range] at hcl
    obtain ⟨e, he, c, hc, rfl⟩ := hcl
    obtain ⟨heE, hne, h1, h2⟩ := mem_goodEdges.1 he
    have hadj : (ofEdges n E).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ := ofEdges_adj_of_mem heE hne h1 h2
    have hdiff := C.valid hadj
    by_cases hc1 : (C ⟨e.1, h1⟩).val = c
    · refine ⟨nl (cellVar k e.2 c), by simp, ?_⟩
      rw [litVal_nl, tableAssign_cell C h2 hc]
      have : (C ⟨e.2, h2⟩).val ≠ c := fun h => hdiff (Fin.ext (hc1.trans h.symm))
      simp [this]
    · refine ⟨nl (cellVar k e.1 c), by simp, ?_⟩
      rw [litVal_nl, tableAssign_cell C h1 hc]
      simp [hc1]
  · intro cl hcl
    simp only [colPre, List.mem_map, List.mem_range] at hcl
    obtain ⟨i, hi, rfl⟩ := hcl
    obtain ⟨hv, hCi⟩ := hK i hi
    refine ⟨pl (cellVar k (K.getD i 0) i), List.mem_singleton_self _, ?_⟩
    rw [litVal_pl, tableAssign_cell C hv (by omega), hCi]
    exact decide_eq_true rfl

/-- **Symmetry breaking, proved.** If the graph is `k`-colourable and `K` is a clique of at most `k` vertices,
some `k`-colouring gives the `i`-th vertex of `K` colour `i`. -/
theorem exists_coloring_pre {n k : ℕ} {E : List (ℕ × ℕ)} {K : List ℕ} (hc : (ofEdges n E).Colorable k)
    (hK : cliqueOK n E K = true) (hlen : K.length ≤ k) :
    ∃ C : (ofEdges n E).Coloring (Fin k),
      ∀ i < K.length, ∃ hv : K.getD i 0 < n, (C ⟨K.getD i 0, hv⟩).val = i := by
  classical
  obtain ⟨C0⟩ := hc
  obtain ⟨hnd, hlt, hadj⟩ := cliqueOK_sound hK
  set r := K.length with hr
  have hmem : ∀ i < r, K.getD i 0 ∈ K := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hvlt : ∀ i < r, K.getD i 0 < n := fun i hi => hlt _ (hmem i hi)
  -- the clique's vertex `i` and its colour under `C0`
  let kv : Fin r → Fin n := fun i => ⟨K.getD i.val 0, hvlt i.val i.isLt⟩
  have hkv_inj : Function.Injective kv := by
    intro i j hij
    have h' : K.getD i.val 0 = K.getD j.val 0 := congrArg Fin.val hij
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h')
  have hcol_inj : Function.Injective (fun i => C0 (kv i)) := by
    intro i j hij
    by_contra hne
    have hne' : kv i ≠ kv j := fun h => hne (hkv_inj h)
    have hval : (kv i).val ≠ (kv j).val := fun h => hne' (Fin.ext h)
    have hA : (ofEdges n E).Adj (kv i) (kv j) :=
      ⟨hne', hadj _ (hmem i.val i.isLt) _ (hmem j.val j.isLt) hval⟩
    exact C0.valid hA hij
  -- the colours used on the clique, and the first `r` colours
  let p : Fin k → Prop := fun x => ∃ i : Fin r, C0 (kv i) = x
  let q : Fin k → Prop := fun x => x.val < r
  let g : {x // q x} → {x // p x} := fun y => ⟨C0 (kv ⟨y.1.val, y.2⟩), ⟨_, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro y1 y2 h12
      have h' : C0 (kv ⟨y1.1.val, y1.2⟩) = C0 (kv ⟨y2.1.val, y2.2⟩) := congrArg Subtype.val h12
      have h'' : (y1.1.val : ℕ) = y2.1.val := Fin.mk.inj_iff.1 (hcol_inj h')
      exact Subtype.ext (Fin.ext h'')
    · rintro ⟨x, i, rfl⟩
      exact ⟨⟨⟨i.val, by omega⟩, i.isLt⟩, rfl⟩
  let e : {x // p x} ≃ {x // q x} := (Equiv.ofBijective g hg).symm
  let σ : Equiv.Perm (Fin k) := e.extendSubtype
  refine ⟨(Embedding.completeGraph σ.toEmbedding).toHom.comp C0, ?_⟩
  intro i hi
  refine ⟨hvlt i hi, ?_⟩
  have hp : p (C0 (kv ⟨i, hi⟩)) := ⟨_, rfl⟩
  have h1 : σ (C0 (kv ⟨i, hi⟩)) = e ⟨_, hp⟩ := Equiv.extendSubtype_apply_of_mem e _ hp
  have h2 : g ⟨⟨i, by omega⟩, hi⟩ = ⟨C0 (kv ⟨i, hi⟩), hp⟩ := rfl
  have h3 : e ⟨_, hp⟩ = ⟨⟨i, by omega⟩, hi⟩ := by
    rw [← h2]
    exact (Equiv.ofBijective g hg).symm_apply_apply _
  show (σ (C0 (kv ⟨i, hi⟩))).val = i
  rw [h1, h3]

/-- **The bridge.** An unsatisfiable `colorCNF` with a clique `K` of at most `k` vertices: no `k`-colouring. -/
theorem not_colorable_of_unsat {n k : ℕ} {E : List (ℕ × ℕ)} {K : List ℕ} (hU : Unsat (colorCNF n k E K))
    (hK : cliqueOK n E K = true) (hlen : K.length ≤ k) : ¬ (ofEdges n E).Colorable k := by
  intro hc
  obtain ⟨C, hC⟩ := exists_coloring_pre hc hK hlen
  exact hU _ (colorCNF_sat C hC hlen)

/-- An unsatisfiable `colorCNF n k E K` bounds the chromatic number from below. -/
theorem le_chromaticNumber_of_unsat {n k : ℕ} {E : List (ℕ × ℕ)} {K : List ℕ} (hU : Unsat (colorCNF n k E K))
    (hK : cliqueOK n E K = true) (hlen : K.length ≤ k) : ((k + 1 : ℕ) : ℕ∞) ≤ (ofEdges n E).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra hlt
  push Not at hlt
  exact not_colorable_of_unsat hU hK hlen (hm.mono (by omega))

/-- A `(k+1)`-colouring table and an unsatisfiable `colorCNF n k E K` give the chromatic number `k + 1`. -/
theorem chromaticNumber_eq_of_unsat {n k : ℕ} {E : List (ℕ × ℕ)} {col K : List ℕ}
    (hcol : colOK n (k + 1) E col = true) (hU : Unsat (colorCNF n k E K)) (hK : cliqueOK n E K = true)
    (hlen : K.length ≤ k) : (ofEdges n E).chromaticNumber = k + 1 := by
  have := (chromaticNumber_eq_iff_colorable_not_colorable (G := ofEdges n E) (n := k)).2
    ⟨colorable_of_colOK hcol, not_colorable_of_unsat hU hK hlen⟩
  exact_mod_cast this

/-- The same, with the LRAT certificate checked by the kernel's replay (`SatGlue.checkL`). -/
theorem chromaticNumber_eq_of_checkL {n k : ℕ} {E : List (ℕ × ℕ)} {col K steps : List ℕ}
    (hcol : colOK n (k + 1) E col = true) (hcert : SatGlue.checkL (colorCNF n k E K) steps = true)
    (hK : cliqueOK n E K = true) (hlen : K.length ≤ k) : (ofEdges n E).chromaticNumber = k + 1 :=
  chromaticNumber_eq_of_unsat hcol (SatGlue.checkL_sound _ _ hcert) hK hlen

end GraphCert
