import Mathlib

/-!
# SatEncodings: from a SAT encoding to a Lean statement

A CNF refuted by an LRAT certificate says nothing about mathematics until each clause family is shown to hold
for every object of interest. This file proves that once per encoding: for each encoding there is
* an **extension theorem** (the direction an UNSAT certificate needs): an assignment of the original variables
  that meets the constraint extends to the auxiliary variables so that every clause of the encoding holds, and,
  for the counters, reachability and bounded walks,
* a **completeness theorem** (the direction a satisfying assignment needs): any assignment satisfying the clauses
  meets the constraint on the original variables.

Coding (the same as `KernelLrat`): a literal is a natural number, `2 v` is the variable `v` and
`2 v + 1` its negation; a clause is a `List ℕ`; an assignment is `ℕ → Bool`. DIMACS variables start at 1.

Contents (in file order).
1. CNF semantics: `litVal`, `ClauseSat`, `CnfSat`, `Unsat`, `pl`, `nl`, `compl`, `taut`; clauses with constants
   (`ELit`, `fold`, `build`) that mirror Python CNF builders exactly (TRUE drops a clause, FALSE literals vanish,
   tautologies and repeated literals are removed).
2. Counting: `cnt τ xs i`, the number of true literals among the first `i` of `xs`.
3. The canonical extension `extend` of an assignment to auxiliary variables given by an injective layout.
4. Sinz's sequential counter, rectangular registers `base + (i-1) K + j`: `sinzAtMost` / `sinzAtLeast`
   (the layout of `sinz_at_most` in `tools/sat/satenc.py`).
5. Compatible families avoiding forbidden sets: `familyCNF` (selectors, conflict clauses and a counter) and the bridge
   theorem `card_lt_of_unsat`.
6. Symmetry: `code`, `exists_lexLeader` (coverage from the least code, no counting), `lexChain(s)` in
   the format of `tools/sat/symcheck_cnf.py`, `symOK`, `cnfSat_permA`, `cnt_permA`, `card_lt_of_unsat_lex`,
   `of_orbit_reps`, `first_hit_split`, `forbidden_image`.
7. A one-directional at-least (down) counter: `seqAtLeastDown`.
8. Reachability / acyclicity (a standard reachability encoding): `reachClauses`.
9. pysat's `CardEnc` with `EncType.seqcounter`: `pysatAtMost` / `pysatAtLeast` (checked against pysat 1.9 on
   1,372 cases).
10. A totalizer (Bailleux–Boufkhad) with heap-numbered nodes: `totAtMost` / `totAtLeast`.
11. `familyCNFp` (pysat's sequential counter) and `familyCNFd` (the down counter) with their
    bridge theorems.
12. Bounded walks (`walkClauses`): "a walk of length 1 … d from u reaches v", extension and completeness.
13. Order encodings: `geLit` (ladder `[ℓ ≥ v]`), `precLit` (`[p ≺ q]`), their canonical values, and the ladder and
    transitivity clauses (bricks for CNFs whose variables encode integer labels and orders).
The counters, reachability and bounded walks have an extension theorem (`…_extend`) and a completeness theorem
(`…_complete`); the families (`familyCNF_sat`), the lex-leader chains (`lexChain_extend`, `lexChains_extend`) and the
order-encoding bricks have the extension direction only. The Python mirrors are in `tools/sat/satenc.py`; when this
file was written, the Lean generators and the mirrors were compared on 385 inputs and produced identical clause
lists. Nothing here uses `sorry`.

Every theorem is proved for all inputs; nothing here is evaluated. The LRAT side is `SatCert.KernelLrat`, and
`SatCert.Glue` connects the two: an accepted LRAT proof of a CNF built here gives `Unsat` of that CNF.
-/

namespace SatEncodings

/-! ## 1. CNF semantics -/

/-- The value of a literal code under an assignment. -/
def litVal (τ : ℕ → Bool) (l : ℕ) : Bool := if l % 2 = 0 then τ (l / 2) else !τ (l / 2)

/-- A clause is satisfied when one of its literals is true. -/
def ClauseSat (τ : ℕ → Bool) (c : List ℕ) : Prop := ∃ l ∈ c, litVal τ l = true

/-- All clauses are satisfied. -/
def CnfSat (τ : ℕ → Bool) (F : List (List ℕ)) : Prop := ∀ c ∈ F, ClauseSat τ c

/-- No assignment satisfies `F`. -/
def Unsat (F : List (List ℕ)) : Prop := ∀ τ, ¬ CnfSat τ F

/-- The positive literal of variable `v`. -/
def pl (v : ℕ) : ℕ := 2 * v

/-- The negative literal of variable `v`. -/
def nl (v : ℕ) : ℕ := 2 * v + 1

/-- The complementary literal. -/
def compl (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

/-- The clause `x₀ ∨ ¬x₀`, true under every assignment (variable 0 is never a DIMACS variable). Generators map
invalid codes to it. -/
def taut : List ℕ := [0, 1]

/-- A DIMACS literal (nonzero integer) as a literal code. -/
def ofInt (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * z.natAbs + 1

@[simp] theorem litVal_pl (τ : ℕ → Bool) (v : ℕ) : litVal τ (pl v) = τ v := by
  unfold litVal pl
  rw [if_pos (by omega)]
  congr 1
  omega

@[simp] theorem litVal_nl (τ : ℕ → Bool) (v : ℕ) : litVal τ (nl v) = !τ v := by
  unfold litVal nl
  rw [if_neg (by omega)]
  congr 2
  omega

@[simp] theorem litVal_compl (τ : ℕ → Bool) (l : ℕ) : litVal τ (compl l) = !litVal τ l := by
  unfold litVal compl
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]

theorem compl_compl (l : ℕ) : compl (compl l) = l := by
  unfold compl
  by_cases h : l % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
    omega
  · rw [if_neg h, if_pos (by omega)]
    omega

@[simp] theorem compl_pl (v : ℕ) : compl (pl v) = nl v := by
  unfold compl pl nl
  rw [if_pos (by omega)]

@[simp] theorem compl_nl (v : ℕ) : compl (nl v) = pl v := by
  unfold compl pl nl
  rw [if_neg (by omega)]
  omega

/-- The variable of a literal code. -/
theorem litVal_congr {τ τ' : ℕ → Bool} {l : ℕ} (h : τ (l / 2) = τ' (l / 2)) : litVal τ l = litVal τ' l := by
  unfold litVal
  rw [h]

theorem clauseSat_taut (τ : ℕ → Bool) : ClauseSat τ taut := by
  cases h : τ 0
  · exact ⟨1, by simp [taut], by simp [litVal, h]⟩
  · exact ⟨0, by simp [taut], by simp [litVal, h]⟩

/-- An assignment satisfies `F ++ G` exactly when it satisfies `F` and `G`. -/
theorem cnfSat_append {τ : ℕ → Bool} {F G : List (List ℕ)} :
    CnfSat τ (F ++ G) ↔ CnfSat τ F ∧ CnfSat τ G := by
  unfold CnfSat
  simp only [List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc

/-- An assignment that satisfies `G` satisfies every CNF whose clauses all occur in `G`. -/
theorem cnfSat_of_subset {τ : ℕ → Bool} {F G : List (List ℕ)} (hsub : ∀ c ∈ F, c ∈ G) (h : CnfSat τ G) :
    CnfSat τ F := fun c hc => h c (hsub c hc)

/-- Every variable of `F` is at most `N`. -/
def VarsLe (F : List (List ℕ)) (N : ℕ) : Prop := ∀ c ∈ F, ∀ l ∈ c, l / 2 ≤ N

/-- A clause list depends only on the values of its variables. -/
theorem cnfSat_congr {τ τ' : ℕ → Bool} {F : List (List ℕ)} {N : ℕ} (hF : VarsLe F N)
    (h : ∀ v ≤ N, τ v = τ' v) : CnfSat τ F ↔ CnfSat τ' F := by
  unfold CnfSat ClauseSat
  constructor
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, by rw [← litVal_congr (h _ (hF c hc l hl))]; exact hv⟩
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, by rw [litVal_congr (h _ (hF c hc l hl))]; exact hv⟩

/-! ### Clauses with constants

Python CNF builders write a clause from literals and the constants TRUE/FALSE: a clause with TRUE is dropped,
FALSE literals are removed, and a clause with a literal and its negation (a tautology) is dropped. `build`
does exactly that, so that the Lean clause list has the same clauses in the same order as the DIMACS file
(LRAT proofs name original clauses by their position). Duplicate literals and the order of literals inside a
clause do not matter to an LRAT checker. -/

/-- A literal or a constant. -/
inductive ELit where
  | lit (l : ℕ)
  | tt
  | ff

namespace ELit

/-- Its value. -/
def val (τ : ℕ → Bool) : ELit → Bool
  | lit l => litVal τ l
  | tt => true
  | ff => false

/-- Its negation. -/
def neg : ELit → ELit
  | lit l => lit (compl l)
  | tt => ff
  | ff => tt

@[simp] theorem val_neg (τ : ℕ → Bool) (e : ELit) : e.neg.val τ = !e.val τ := by
  cases e <;> simp [neg, val]

@[simp] theorem val_lit (τ : ℕ → Bool) (l : ℕ) : (lit l).val τ = litVal τ l := rfl
@[simp] theorem val_tt (τ : ℕ → Bool) : tt.val τ = true := rfl
@[simp] theorem val_ff (τ : ℕ → Bool) : ff.val τ = false := rfl

end ELit

/-- A clause with constants is satisfied. -/
def ESat (τ : ℕ → Bool) (c : List ELit) : Prop := ∃ e ∈ c, e.val τ = true

/-- The literal codes of a clause with constants (constants removed). -/
def litsOf : List ELit → List ℕ
  | [] => []
  | ELit.lit l :: es => l :: litsOf es
  | _ :: es => litsOf es

/-- The clause contains the constant TRUE. -/
def hasTT : List ELit → Bool
  | [] => false
  | ELit.tt :: _ => true
  | _ :: es => hasTT es

/-- The clause contains a literal and its negation. -/
def isTaut (c : List ℕ) : Bool := c.any (fun l => c.contains (compl l))

/-- The clause a CNF builder writes (`none`: the clause is dropped). -/
def fold (c : List ELit) : Option (List ℕ) :=
  if hasTT c then none else if isTaut (litsOf c) then none else some (litsOf c)

/-- Remove repeated literals (an LRAT checker's unit propagation may count a repeated literal twice). -/
def dedupL : List ℕ → List ℕ
  | [] => []
  | l :: ls => if ls.contains l then dedupL ls else l :: dedupL ls

/-- The clause list a CNF builder writes (constants folded, tautologies dropped, repeated literals removed). -/
def build (cs : List (List ELit)) : List (List ℕ) := cs.filterMap (fun c => (fold c).map dedupL)

theorem mem_dedupL {l : ℕ} : ∀ {xs : List ℕ}, l ∈ dedupL xs ↔ l ∈ xs
  | [] => by simp [dedupL]
  | x :: xs => by
    unfold dedupL
    split_ifs with h
    · rw [mem_dedupL]
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · simpa using h
        · exact h'
    · simp only [List.mem_cons, mem_dedupL]

theorem clauseSat_dedupL {τ : ℕ → Bool} {c : List ℕ} : ClauseSat τ (dedupL c) ↔ ClauseSat τ c := by
  unfold ClauseSat
  simp only [mem_dedupL]

theorem mem_litsOf {l : ℕ} : ∀ {c : List ELit}, l ∈ litsOf c ↔ ELit.lit l ∈ c
  | [] => by simp [litsOf]
  | ELit.lit l' :: es => by
    simp only [litsOf, List.mem_cons, mem_litsOf, ELit.lit.injEq]
  | ELit.tt :: es => by simp [litsOf, mem_litsOf]
  | ELit.ff :: es => by simp [litsOf, mem_litsOf]

theorem hasTT_iff : ∀ {c : List ELit}, hasTT c = true ↔ ELit.tt ∈ c
  | [] => by simp [hasTT]
  | ELit.lit l :: es => by simp [hasTT, hasTT_iff]
  | ELit.tt :: es => by simp [hasTT]
  | ELit.ff :: es => by simp [hasTT, hasTT_iff]

theorem fold_sound {τ : ℕ → Bool} {c : List ELit} {c' : List ℕ} (h : fold c = some c') (hs : ESat τ c) :
    ClauseSat τ c' := by
  unfold fold at h
  split_ifs at h
  cases h
  obtain ⟨e, he, hv⟩ := hs
  cases e with
  | lit l => exact ⟨l, mem_litsOf.2 he, hv⟩
  | tt => simp_all [← hasTT_iff]
  | ff => simp [ELit.val] at hv

theorem esat_of_fold_none {τ : ℕ → Bool} {c : List ELit} (h : fold c = none) : ESat τ c := by
  unfold fold at h
  split_ifs at h with h1 h2
  · exact ⟨ELit.tt, hasTT_iff.1 h1, rfl⟩
  · unfold isTaut at h2
    obtain ⟨l, hl, hc⟩ := List.any_eq_true.1 h2
    have hc' : compl l ∈ litsOf c := by simpa using hc
    cases hv : litVal τ l
    · exact ⟨ELit.lit (compl l), mem_litsOf.1 hc', by simp [hv]⟩
    · exact ⟨ELit.lit l, mem_litsOf.1 hl, hv⟩

theorem esat_of_fold_some {τ : ℕ → Bool} {c : List ELit} {c' : List ℕ} (h : fold c = some c')
    (hs : ClauseSat τ c') : ESat τ c := by
  unfold fold at h
  split_ifs at h
  cases h
  obtain ⟨l, hl, hv⟩ := hs
  exact ⟨ELit.lit l, mem_litsOf.1 hl, hv⟩

/-- **Extension direction of `build`.** -/
theorem build_sound {τ : ℕ → Bool} {cs : List (List ELit)} (h : ∀ c ∈ cs, ESat τ c) : CnfSat τ (build cs) := by
  intro c' hc'
  obtain ⟨c, hc, hf⟩ := List.mem_filterMap.1 hc'
  obtain ⟨c'', hf', rfl⟩ := Option.map_eq_some_iff.1 hf
  exact clauseSat_dedupL.2 (fold_sound hf' (h c hc))

/-- **Completeness direction of `build`**: dropped clauses are true anyway. -/
theorem build_complete {τ : ℕ → Bool} {cs : List (List ELit)} (h : CnfSat τ (build cs)) : ∀ c ∈ cs, ESat τ c := by
  intro c hc
  cases hf : fold c with
  | none => exact esat_of_fold_none hf
  | some c' =>
    exact esat_of_fold_some hf (clauseSat_dedupL.1 (h (dedupL c') (List.mem_filterMap.2 ⟨c, hc, by rw [hf]; rfl⟩)))

/-! ## 2. Counting -/

/-- The input at 1-based position `i`: `xs[i-1]`, or `ff` outside `1..xs.length`. -/
def inp (xs : List ℕ) (i : ℕ) : ELit := if 1 ≤ i ∧ i ≤ xs.length then ELit.lit (xs.getD (i - 1) 0) else ELit.ff

/-- The number of true literals among the first `i` entries of `xs`. -/
def cnt (τ : ℕ → Bool) (xs : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => cnt τ xs i + (if (inp xs (i + 1)).val τ = true then 1 else 0)

theorem cnt_succ (τ : ℕ → Bool) (xs : List ℕ) (i : ℕ) :
    cnt τ xs (i + 1) = cnt τ xs i + (if (inp xs (i + 1)).val τ = true then 1 else 0) := rfl

theorem cnt_le_succ (τ : ℕ → Bool) (xs : List ℕ) (i : ℕ) : cnt τ xs i ≤ cnt τ xs (i + 1) := by
  rw [cnt_succ]; omega

theorem cnt_succ_le (τ : ℕ → Bool) (xs : List ℕ) (i : ℕ) : cnt τ xs (i + 1) ≤ cnt τ xs i + 1 := by
  rw [cnt_succ]; split_ifs <;> omega

theorem cnt_mono (τ : ℕ → Bool) (xs : List ℕ) {i i' : ℕ} (h : i ≤ i') : cnt τ xs i ≤ cnt τ xs i' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (cnt_le_succ τ xs _)

theorem cnt_le (τ : ℕ → Bool) (xs : List ℕ) : ∀ i, cnt τ xs i ≤ i
  | 0 => le_rfl
  | i + 1 => (cnt_succ_le τ xs i).trans (by have := cnt_le τ xs i; omega)

theorem cnt_of_true {τ : ℕ → Bool} {xs : List ℕ} {i : ℕ} (h : (inp xs (i + 1)).val τ = true) :
    cnt τ xs (i + 1) = cnt τ xs i + 1 := by
  rw [cnt_succ, if_pos h]

theorem cnt_of_false {τ : ℕ → Bool} {xs : List ℕ} {i : ℕ} (h : (inp xs (i + 1)).val τ = false) :
    cnt τ xs (i + 1) = cnt τ xs i := by
  rw [cnt_succ, if_neg (by simp [h])]
  rfl

/-- Past the end nothing is counted. -/
theorem cnt_eq_of_le {τ : ℕ → Bool} {xs : List ℕ} (i : ℕ) (h : xs.length ≤ i) :
    cnt τ xs i = cnt τ xs xs.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => rfl
  | succ d ih =>
    have hf : (inp xs (xs.length + d + 1)).val τ = false := by
      unfold inp
      rw [if_neg (by omega)]
      rfl
    rw [← Nat.add_assoc, cnt_of_false hf, ih (by omega)]

theorem cnt_congr {τ τ' : ℕ → Bool} {xs : List ℕ} (h : ∀ l ∈ xs, litVal τ l = litVal τ' l) :
    ∀ i, cnt τ xs i = cnt τ' xs i
  | 0 => rfl
  | i + 1 => by
    have hv : (inp xs (i + 1)).val τ = (inp xs (i + 1)).val τ' := by
      unfold inp
      split_ifs with hi
      · simp only [ELit.val_lit]
        apply h
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      · rfl
    rw [cnt_succ, cnt_succ, cnt_congr h i, hv]

theorem inp_map_compl (xs : List ℕ) (i : ℕ) (τ : ℕ → Bool) (hi : 1 ≤ i ∧ i ≤ xs.length) :
    (inp (xs.map compl) i).val τ = !(inp xs i).val τ := by
  unfold inp
  rw [if_pos (by simpa using hi), if_pos hi]
  simp only [ELit.val_lit]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
  simp

/-- Counting the complements. -/
theorem cnt_map_compl (τ : ℕ → Bool) (xs : List ℕ) :
    ∀ i, i ≤ xs.length → cnt τ (xs.map compl) i + cnt τ xs i = i
  | 0, _ => rfl
  | i + 1, h => by
    rw [cnt_succ, cnt_succ, inp_map_compl xs (i + 1) τ ⟨by omega, h⟩]
    have := cnt_map_compl τ xs i (by omega)
    cases (inp xs (i + 1)).val τ <;> simp <;> omega

/-- The count of the variables `1..n` as a `Finset` card (the usual selector variables `x_v = v`). -/
theorem cnt_selectors (τ : ℕ → Bool) (n : ℕ) :
    cnt τ ((List.range n).map (fun v => pl (v + 1))) n =
      ((Finset.range n).filter (fun v => τ (v + 1) = true)).card := by
  have key : ∀ i ≤ n, cnt τ ((List.range n).map (fun v => pl (v + 1))) i =
      ((Finset.range i).filter (fun v => τ (v + 1) = true)).card := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [cnt_succ, ih (by omega), Finset.range_add_one, Finset.filter_insert]
      have hv : (inp ((List.range n).map (fun v => pl (v + 1))) (i + 1)).val τ = τ (i + 1) := by
        unfold inp
        rw [if_pos (by simp; omega)]
        simp only [ELit.val_lit, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      rw [hv]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
  exact key n le_rfl

/-! ## 3. The canonical extension -/

open Classical in
/-- Set each auxiliary variable `lay p` (`valid p`) to `val p`; every other variable keeps its value under `τ0`.
Used only in proofs. -/
noncomputable def extend {P : Type*} (valid : P → Prop) (lay : P → ℕ) (val : P → Bool) (τ0 : ℕ → Bool)
    (v : ℕ) : Bool :=
  if h : ∃ p, valid p ∧ lay p = v then val h.choose else τ0 v

theorem extend_lay {P : Type*} {valid : P → Prop} {lay : P → ℕ} {val : P → Bool} {τ0 : ℕ → Bool}
    (hinj : ∀ p q, valid p → valid q → lay p = lay q → p = q) {p : P} (hp : valid p) :
    extend valid lay val τ0 (lay p) = val p := by
  have h : ∃ q, valid q ∧ lay q = lay p := ⟨p, hp, rfl⟩
  unfold extend
  rw [dif_pos h]
  congr 1
  exact hinj _ _ h.choose_spec.1 hp h.choose_spec.2

theorem extend_other {P : Type*} {valid : P → Prop} {lay : P → ℕ} {val : P → Bool} {τ0 : ℕ → Bool} {v : ℕ}
    (hv : ∀ p, valid p → lay p ≠ v) : extend valid lay val τ0 v = τ0 v := by
  unfold extend
  rw [dif_neg]
  rintro ⟨p, hp, h⟩
  exact hv p hp h

/-- Two rows of a rectangular layout: `a * K + b = a' * K + b'` with `b, b' < K` forces `a = a'`, `b = b'`. -/
theorem rect_inj {K a b a' b' : ℕ} (hb : b < K) (hb' : b' < K) (h : a * K + b = a' * K + b') :
    a = a' ∧ b = b' := by
  have h1 : (a * K + b) / K = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (a' * K + b') / K = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← h1, ← h2, h]
  subst ha
  exact ⟨rfl, by omega⟩


/-! ## 4. Cardinality

Small helpers: a clause of one, two or three literals is satisfied when one of them is true. -/

theorem sat1 {τ : ℕ → Bool} {a : ℕ} (h : litVal τ a = true) : ClauseSat τ [a] := ⟨a, by simp, h⟩

theorem sat2 {τ : ℕ → Bool} {a b : ℕ} (h : litVal τ a = true ∨ litVal τ b = true) : ClauseSat τ [a, b] := by
  rcases h with h | h
  · exact ⟨a, by simp, h⟩
  · exact ⟨b, by simp, h⟩

theorem sat3 {τ : ℕ → Bool} {a b c : ℕ} (h : litVal τ a = true ∨ litVal τ b = true ∨ litVal τ c = true) :
    ClauseSat τ [a, b, c] := by
  rcases h with h | h | h
  · exact ⟨a, by simp, h⟩
  · exact ⟨b, by simp, h⟩
  · exact ⟨c, by simp, h⟩

theorem of_sat1 {τ : ℕ → Bool} {a : ℕ} (h : ClauseSat τ [a]) : litVal τ a = true := by
  obtain ⟨l, hl, hv⟩ := h
  simp only [List.mem_singleton] at hl
  rw [← hl]; exact hv

theorem of_sat2 {τ : ℕ → Bool} {a b : ℕ} (h : ClauseSat τ [a, b]) : litVal τ a = true ∨ litVal τ b = true := by
  obtain ⟨l, hl, hv⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact Or.inl hv
  · exact Or.inr hv

theorem of_sat3 {τ : ℕ → Bool} {a b c : ℕ} (h : ClauseSat τ [a, b, c]) :
    litVal τ a = true ∨ litVal τ b = true ∨ litVal τ c = true := by
  obtain ⟨l, hl, hv⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr hv)

/-- The input literal at 1-based position `i` as a code (`xs[i-1]`). -/
def at1 (xs : List ℕ) (i : ℕ) : ℕ := xs.getD (i - 1) 0

theorem litVal_at1 {τ : ℕ → Bool} {xs : List ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ xs.length) :
    litVal τ (at1 xs i) = (inp xs i).val τ := by
  unfold inp at1
  rw [if_pos ⟨h1, h2⟩]
  rfl

/-- `cnt` one step back, in the form the counter proofs use. -/
theorem cnt_pred (τ : ℕ → Bool) (xs : List ℕ) {i : ℕ} (hi : 1 ≤ i) :
    cnt τ xs i = cnt τ xs (i - 1) + (if (inp xs i).val τ = true then 1 else 0) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [cnt_succ, Nat.add_sub_cancel]

theorem cnt_zero_of_false {τ : ℕ → Bool} {xs : List ℕ} (h : ∀ x ∈ xs, litVal τ x = false) :
    ∀ i, cnt τ xs i = 0
  | 0 => rfl
  | i + 1 => by
    rw [cnt_succ, cnt_zero_of_false h i]
    have : (inp xs (i + 1)).val τ = false := by
      unfold inp
      split_ifs with hi
      · simp only [ELit.val_lit]
        apply h
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      · rfl
    simp [this]

/-! ### 4.1 Sinz's sequential counter, rectangular layout

"At most `K` of `y₁ … yₙ`" with registers `s(i, j) = base + (i - 1) K + j` (`1 ≤ i ≤ n - 1`, `1 ≤ j ≤ K`),
meaning "at least `j` of `y₁ … yᵢ`". Clauses, in this order:
`¬y₁ ∨ s(1,1)`; `¬s(1,j)` (`2 ≤ j ≤ K`); for `i = 2 … n-1`: `¬yᵢ ∨ s(i,1)`, `¬s(i-1,1) ∨ s(i,1)`, then for
`j = 2 … K`: `¬yᵢ ∨ ¬s(i-1,j-1) ∨ s(i,j)` and `¬s(i-1,j) ∨ s(i,j)`, then `¬yᵢ ∨ ¬s(i-1,K)`; finally
`¬yₙ ∨ ¬s(n-1,K)`. "At least `k` of `x₁ … xₙ`" is "at most `n - k` of `¬x₁ … ¬xₙ`" (same layout); with
`k > n` it is the empty clause and with `k = n` the units `xᵢ`. -/

/-- Register `s(i, j)`. -/
def sinzVar (K base i j : ℕ) : ℕ := base + (i - 1) * K + j

/-- The general case (`K ≥ 1`, at least two inputs). -/
def sinzGen (ys : List ℕ) (K base : ℕ) : List (List ℕ) :=
  [[compl (at1 ys 1), pl (sinzVar K base 1 1)]] ++
  ((List.range (K - 1)).map fun j0 => [nl (sinzVar K base 1 (j0 + 2))]) ++
  ((List.range (ys.length - 2)).flatMap fun i0 =>
    [[compl (at1 ys (i0 + 2)), pl (sinzVar K base (i0 + 2) 1)],
      [nl (sinzVar K base (i0 + 1) 1), pl (sinzVar K base (i0 + 2) 1)]] ++
    ((List.range (K - 1)).flatMap fun j0 =>
      [[compl (at1 ys (i0 + 2)), nl (sinzVar K base (i0 + 1) (j0 + 1)), pl (sinzVar K base (i0 + 2) (j0 + 2))],
        [nl (sinzVar K base (i0 + 1) (j0 + 2)), pl (sinzVar K base (i0 + 2) (j0 + 2))]]) ++
    [[compl (at1 ys (i0 + 2)), nl (sinzVar K base (i0 + 1) K)]]) ++
  [[compl (at1 ys ys.length), nl (sinzVar K base (ys.length - 1) K)]]

/-- Sinz's "at most `K` of `ys`" (the layout and order above). -/
def sinzAtMost (ys : List ℕ) (K base : ℕ) : List (List ℕ) :=
  if K = 0 then ys.map (fun y => [compl y]) else if ys.length ≤ 1 then [] else sinzGen ys K base

/-- "At least `k` of `xs`": at most `n - k` of the complements; the empty clause if `k > n`. -/
def sinzAtLeast (xs : List ℕ) (k base : ℕ) : List (List ℕ) :=
  if xs.length < k then [[]] else sinzAtMost (xs.map compl) (xs.length - k) base

section sinz

variable {τ : ℕ → Bool} {ys : List ℕ} {K base : ℕ}

/-- The canonical value of every register. -/
def SinzCanon (τ : ℕ → Bool) (ys : List ℕ) (K base : ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i + 1 ≤ ys.length → 1 ≤ j → j ≤ K → τ (sinzVar K base i j) = decide (j ≤ cnt τ ys i)

theorem sinzGen_sound (hn : 2 ≤ ys.length) (hK : 1 ≤ K) (hR : SinzCanon τ ys K base)
    (hle : cnt τ ys ys.length ≤ K) : CnfSat τ (sinzGen ys K base) := by
  have hcnt : ∀ i, i ≤ ys.length → cnt τ ys i ≤ K := fun i hi => (cnt_mono τ ys hi).trans hle
  have hy : ∀ i, 1 ≤ i → i ≤ ys.length → litVal τ (at1 ys i) = (inp ys i).val τ :=
    fun i h1 h2 => litVal_at1 h1 h2
  have hstep : ∀ i, 1 ≤ i → i ≤ ys.length →
      cnt τ ys i = cnt τ ys (i - 1) + (if (inp ys i).val τ = true then 1 else 0) :=
    fun i h1 _ => cnt_pred τ ys h1
  have hle1 : cnt τ ys 1 ≤ 1 := cnt_le τ ys 1
  intro c hc
  simp only [sinzGen, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((rfl | ⟨j0, hj0, rfl⟩) | ⟨i0, hi0, ((rfl | rfl) | ⟨j0, hj0, rfl | rfl⟩) | rfl⟩) | rfl)
  · -- ¬y₁ ∨ s(1,1)
    apply sat2
    rw [litVal_compl, hy 1 le_rfl (by omega), litVal_pl, hR 1 1 le_rfl (by omega) le_rfl hK]
    have := hstep 1 le_rfl (by omega)
    cases h : (inp ys 1).val τ <;> simp_all
  · -- ¬s(1,j), j ≥ 2
    apply sat1
    rw [litVal_nl, hR 1 (j0 + 2) le_rfl (by omega) (by omega) (by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le]
    omega
  · -- ¬yᵢ ∨ s(i,1)
    apply sat2
    rw [litVal_compl, hy (i0 + 2) (by omega) (by omega), litVal_pl,
      hR (i0 + 2) 1 (by omega) (by omega) le_rfl hK]
    have := hstep (i0 + 2) (by omega) (by omega)
    cases h : (inp ys (i0 + 2)).val τ <;> simp_all
  · -- ¬s(i-1,1) ∨ s(i,1)
    apply sat2
    rw [litVal_nl, litVal_pl, hR (i0 + 1) 1 (by omega) (by omega) le_rfl hK,
      hR (i0 + 2) 1 (by omega) (by omega) le_rfl hK]
    have := cnt_mono τ ys (show i0 + 1 ≤ i0 + 2 by omega)
    by_cases h : 1 ≤ cnt τ ys (i0 + 1) <;> simp [h] <;> omega
  · -- ¬yᵢ ∨ ¬s(i-1,j-1) ∨ s(i,j)
    apply sat3
    rw [litVal_compl, hy (i0 + 2) (by omega) (by omega), litVal_nl, litVal_pl,
      hR (i0 + 1) (j0 + 1) (by omega) (by omega) (by omega) (by omega),
      hR (i0 + 2) (j0 + 2) (by omega) (by omega) (by omega) (by omega)]
    have := hstep (i0 + 2) (by omega) (by omega)
    simp only [show i0 + 2 - 1 = i0 + 1 by omega] at this
    cases h : (inp ys (i0 + 2)).val τ
    · simp
    · simp only [h, if_true] at this
      by_cases h2 : j0 + 1 ≤ cnt τ ys (i0 + 1) <;> simp [h2] <;> omega
  · -- ¬s(i-1,j) ∨ s(i,j)
    apply sat2
    rw [litVal_nl, litVal_pl, hR (i0 + 1) (j0 + 2) (by omega) (by omega) (by omega) (by omega),
      hR (i0 + 2) (j0 + 2) (by omega) (by omega) (by omega) (by omega)]
    have := cnt_mono τ ys (show i0 + 1 ≤ i0 + 2 by omega)
    by_cases h : j0 + 2 ≤ cnt τ ys (i0 + 1) <;> simp [h] <;> omega
  · -- ¬yᵢ ∨ ¬s(i-1,K), i ≤ n - 1
    apply sat2
    rw [litVal_compl, hy (i0 + 2) (by omega) (by omega), litVal_nl,
      hR (i0 + 1) K (by omega) (by omega) hK le_rfl]
    have := hstep (i0 + 2) (by omega) (by omega)
    simp only [show i0 + 2 - 1 = i0 + 1 by omega] at this
    have hc2 := hcnt (i0 + 2) (by omega)
    cases h : (inp ys (i0 + 2)).val τ
    · simp
    · simp only [h, if_true] at this
      right
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le]
      omega
  · -- ¬yₙ ∨ ¬s(n-1,K)
    apply sat2
    rw [litVal_compl, hy ys.length (by omega) le_rfl, litVal_nl,
      hR (ys.length - 1) K (by omega) (by omega) hK le_rfl]
    have := hstep ys.length (by omega) le_rfl
    cases h : (inp ys ys.length).val τ
    · simp
    · simp only [h, if_true] at this
      right
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le]
      omega

theorem mem_sinzGen_first : [compl (at1 ys 1), pl (sinzVar K base 1 1)] ∈ sinzGen ys K base := by
  simp [sinzGen]

theorem mem_sinzGen_unit (i : ℕ) (h1 : 2 ≤ i) (h2 : i + 1 ≤ ys.length) :
    [compl (at1 ys i), pl (sinzVar K base i 1)] ∈ sinzGen ys K base := by
  simp only [sinzGen, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
  refine Or.inl (Or.inr ⟨i - 2, by omega, Or.inl (Or.inl (Or.inl ?_))⟩)
  rw [show i - 2 + 2 = i by omega]

theorem mem_sinzGen_mono1 (i : ℕ) (h1 : 2 ≤ i) (h2 : i + 1 ≤ ys.length) :
    [nl (sinzVar K base (i - 1) 1), pl (sinzVar K base i 1)] ∈ sinzGen ys K base := by
  simp only [sinzGen, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton]
  refine Or.inl (Or.inr ⟨i - 2, by omega, Or.inl (Or.inl (Or.inr (Or.inl ?_)))⟩)
  rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega]

theorem mem_sinzGen_inc (i j : ℕ) (h1 : 2 ≤ i) (h2 : i + 1 ≤ ys.length) (hj1 : 2 ≤ j) (hj2 : j ≤ K) :
    [compl (at1 ys i), nl (sinzVar K base (i - 1) (j - 1)), pl (sinzVar K base i j)] ∈ sinzGen ys K base := by
  simp only [sinzGen, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton]
  refine Or.inl (Or.inr ⟨i - 2, by omega, Or.inl (Or.inr ⟨j - 2, by omega, Or.inl ?_⟩)⟩)
  rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega, show j - 2 + 1 = j - 1 by omega,
    show j - 2 + 2 = j by omega]

theorem mem_sinzGen_mono (i j : ℕ) (h1 : 2 ≤ i) (h2 : i + 1 ≤ ys.length) (hj1 : 2 ≤ j) (hj2 : j ≤ K) :
    [nl (sinzVar K base (i - 1) j), pl (sinzVar K base i j)] ∈ sinzGen ys K base := by
  simp only [sinzGen, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton]
  refine Or.inl (Or.inr ⟨i - 2, by omega, Or.inl (Or.inr ⟨j - 2, by omega, Or.inr (Or.inl ?_)⟩)⟩)
  rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega, show j - 2 + 2 = j by omega]

theorem mem_sinzGen_over (i : ℕ) (h1 : 2 ≤ i) (h2 : i ≤ ys.length) :
    [compl (at1 ys i), nl (sinzVar K base (i - 1) K)] ∈ sinzGen ys K base := by
  by_cases hi : i = ys.length
  · subst hi
    simp [sinzGen]
  · simp only [sinzGen, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton]
    refine Or.inl (Or.inr ⟨i - 2, by omega, Or.inr ?_⟩)
    rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega]
    exact Or.inl rfl

/-- **Completeness of the counter**: in any satisfying assignment a register forced by the count is true. -/
theorem sinzGen_forced (hK : 1 ≤ K) (hsat : CnfSat τ (sinzGen ys K base)) :
    ∀ i, 1 ≤ i → i + 1 ≤ ys.length → ∀ j, 1 ≤ j → j ≤ K → j ≤ cnt τ ys i → τ (sinzVar K base i j) = true := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hi j hj1 hjK hj
    have hstep := cnt_pred τ ys (show 1 ≤ i + 1 by omega)
    rw [Nat.add_sub_cancel] at hstep
    by_cases hi0 : i = 0
    · subst hi0
      have hle1 := cnt_le τ ys (0 + 1)
      have hj' : j = 1 := by omega
      subst hj'
      have hc := of_sat2 (hsat _ mem_sinzGen_first)
      rw [litVal_compl, litVal_at1 le_rfl (by omega), litVal_pl] at hc
      have h1 : (inp ys 1).val τ = true := by
        by_contra hf
        simp only [Bool.not_eq_true] at hf
        simp [cnt, hf] at hj
      simpa [h1] using hc
    · by_cases hprev : j ≤ cnt τ ys i
      · have hs := ih (by omega) (by omega) j hj1 hjK hprev
        by_cases hj1' : j = 1
        · subst hj1'
          have hc := of_sat2 (hsat _ (mem_sinzGen_mono1 (i + 1) (by omega) hi))
          rw [litVal_nl, litVal_pl, Nat.add_sub_cancel, hs] at hc
          simpa using hc
        · have hc := of_sat2 (hsat _ (mem_sinzGen_mono (i + 1) j (by omega) hi (by omega) hjK))
          rw [litVal_nl, litVal_pl, Nat.add_sub_cancel, hs] at hc
          simpa using hc
      · have hx : (inp ys (i + 1)).val τ = true := by
          by_contra hf
          simp only [Bool.not_eq_true] at hf
          simp [hf] at hstep
          omega
        have hy := litVal_at1 (τ := τ) (show 1 ≤ i + 1 by omega) (show i + 1 ≤ ys.length by omega)
        by_cases hj1' : j = 1
        · subst hj1'
          have hc := of_sat2 (hsat _ (mem_sinzGen_unit (i + 1) (by omega) hi))
          rw [litVal_compl, hy, hx, litVal_pl] at hc
          simpa using hc
        · simp only [hx, if_true] at hstep
          have hs := ih (by omega) (by omega) (j - 1) (by omega) (by omega) (by omega)
          have hc := of_sat3 (hsat _ (mem_sinzGen_inc (i + 1) j (by omega) hi (by omega) hjK))
          rw [litVal_compl, hy, hx, litVal_nl, litVal_pl, Nat.add_sub_cancel, hs] at hc
          simpa using hc

theorem sinzGen_complete (hn : 2 ≤ ys.length) (hK : 1 ≤ K) (hsat : CnfSat τ (sinzGen ys K base)) :
    cnt τ ys ys.length ≤ K := by
  have key : ∀ i, i ≤ ys.length → cnt τ ys i ≤ K := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hle := ih (by omega)
      cases hx : (inp ys (i + 1)).val τ
      · rw [cnt_of_false hx]; exact hle
      · rw [cnt_of_true hx]
        by_contra hgt
        have hiK : cnt τ ys i = K := by omega
        have hi1 : 1 ≤ i := by
          by_contra h0
          have : i = 0 := by omega
          subst this
          simp [cnt] at hiK
          omega
        have hs := sinzGen_forced hK hsat i hi1 (by omega) K hK le_rfl (by omega)
        have hc := of_sat2 (hsat _ (mem_sinzGen_over (i + 1) (by omega) hi))
        rw [litVal_compl, litVal_at1 (by omega) hi, hx, litVal_nl, Nat.add_sub_cancel, hs] at hc
        simp at hc
  exact key _ le_rfl

/-- **Completeness of `sinzAtMost`**: a satisfying assignment has at most `K` true literals. -/
theorem sinzAtMost_complete (hsat : CnfSat τ (sinzAtMost ys K base)) : cnt τ ys ys.length ≤ K := by
  unfold sinzAtMost at hsat
  split_ifs at hsat with hK hn
  · subst hK
    have hf : ∀ y ∈ ys, litVal τ y = false := by
      intro y hy
      have := of_sat1 (hsat [compl y] (List.mem_map.2 ⟨y, hy, rfl⟩))
      simpa using this
    rw [cnt_zero_of_false hf]
  · exact (cnt_le τ ys _).trans (by omega)
  · exact sinzGen_complete (by omega) (by omega) hsat

/-- The register layout is injective. -/
theorem sinzVar_inj {K base : ℕ} (hK : 1 ≤ K) {i j i' j' : ℕ} (hi : 1 ≤ i) (hi' : 1 ≤ i') (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hjK : j ≤ K) (hjK' : j' ≤ K) (h : sinzVar K base i j = sinzVar K base i' j') : i = i' ∧ j = j' := by
  unfold sinzVar at h
  have h' : (i - 1) * K + (j - 1) = (i' - 1) * K + (j' - 1) := by omega
  obtain ⟨h1, h2⟩ := rect_inj (by omega) (by omega) h'
  exact ⟨by omega, by omega⟩

/-- **Extension theorem for `sinzAtMost`**: if at most `K` of `ys` are true under `τ0` and every input variable is
at most `base`, some `τ` agreeing with `τ0` on `0 … base` satisfies the counter. -/
theorem sinzAtMost_extend (τ0 : ℕ → Bool) (hvars : ∀ y ∈ ys, y / 2 ≤ base)
    (hle : cnt τ0 ys ys.length ≤ K) : ∃ τ : ℕ → Bool, (∀ v ≤ base, τ v = τ0 v) ∧ CnfSat τ (sinzAtMost ys K base) := by
  let valid : ℕ × ℕ → Prop := fun p => 1 ≤ p.1 ∧ p.1 + 1 ≤ ys.length ∧ 1 ≤ p.2 ∧ p.2 ≤ K
  let lay : ℕ × ℕ → ℕ := fun p => sinzVar K base p.1 p.2
  let val : ℕ × ℕ → Bool := fun p => decide (p.2 ≤ cnt τ0 ys p.1)
  refine ⟨extend valid lay val τ0, ?_, ?_⟩
  · intro v hv
    apply extend_other
    intro p hp hpv
    have : base < lay p := by
      show base < base + (p.1 - 1) * K + p.2
      have := hp.2.2.1
      omega
    omega
  · have hagree : ∀ y ∈ ys, litVal (extend valid lay val τ0) y = litVal τ0 y := by
      intro y hy
      apply litVal_congr
      apply extend_other
      intro p hp hpv
      have hb := hvars y hy
      have : base < lay p := by
        show base < base + (p.1 - 1) * K + p.2
        have := hp.2.2.1
        omega
      omega
    have hcnt : ∀ i, cnt (extend valid lay val τ0) ys i = cnt τ0 ys i := cnt_congr hagree
    unfold sinzAtMost
    split_ifs with hK hn
    · intro c hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
      apply sat1
      rw [litVal_compl, hagree y hy]
      subst hK
      have h0 : cnt τ0 ys ys.length = 0 := by omega
      have hyf : litVal τ0 y = false := by
        cases hv : litVal τ0 y
        · rfl
        · exfalso
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
          have hpos : 1 ≤ cnt τ0 ys (idx + 1) := by
            rw [cnt_succ]
            have : (inp ys (idx + 1)).val τ0 = true := by
              unfold inp
              rw [if_pos ⟨by omega, by omega⟩]
              simp only [ELit.val_lit, Nat.add_sub_cancel]
              rw [List.getD_eq_getElem _ _ hidx]
              exact hv
            simp [this]
          have := cnt_mono τ0 ys (show idx + 1 ≤ ys.length by omega)
          omega
      simp [hyf]
    · intro c hc; simp at hc
    · apply sinzGen_sound (by omega) (by omega)
      · intro i j h1 h2 h3 h4
        show extend valid lay val τ0 (lay (i, j)) = _
        rw [extend_lay (fun p q hp hq hpq => ?_) ⟨h1, h2, h3, h4⟩, hcnt]
        obtain ⟨e1, e2⟩ := sinzVar_inj (by omega) hp.1 hq.1 hp.2.2.1 hq.2.2.1 hp.2.2.2 hq.2.2.2 hpq
        exact Prod.ext e1 e2
      · rw [hcnt]; exact hle

/-- **Extension theorem for `sinzAtLeast`**: if at least `k` of `xs` are true under `τ0` and every input
variable is at most `base`, some `τ` agreeing with `τ0` on `0 … base` satisfies the counter. -/
theorem sinzAtLeast_extend {xs : List ℕ} {k base : ℕ} (τ0 : ℕ → Bool) (hvars : ∀ x ∈ xs, x / 2 ≤ base)
    (hk : k ≤ cnt τ0 xs xs.length) :
    ∃ τ : ℕ → Bool, (∀ v ≤ base, τ v = τ0 v) ∧ CnfSat τ (sinzAtLeast xs k base) := by
  unfold sinzAtLeast
  have hkn : k ≤ xs.length := hk.trans (cnt_le τ0 xs _)
  rw [if_neg (by omega)]
  apply sinzAtMost_extend
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := hvars x hx
    unfold compl
    split_ifs <;> omega
  · have := cnt_map_compl τ0 xs xs.length le_rfl
    rw [List.length_map]
    omega

/-- **Completeness of `sinzAtLeast`**: a satisfying assignment has at least `k` true literals. -/
theorem sinzAtLeast_complete {xs : List ℕ} {k base : ℕ} (hsat : CnfSat τ (sinzAtLeast xs k base)) :
    k ≤ cnt τ xs xs.length := by
  unfold sinzAtLeast at hsat
  split_ifs at hsat with h
  · obtain ⟨l, hl, -⟩ := hsat [] (by simp)
    simp at hl
  · have h1 := sinzAtMost_complete hsat
    rw [List.length_map] at h1
    have := cnt_map_compl τ xs xs.length le_rfl
    omega

end sinz


/-! ## 5. Compatible families avoiding forbidden sets

Vertices `0 … n-1` with selector variables `x_{v+1}`; `compat` says which pairs may be chosen together;
`forb` lists forbidden sets (0-based vertices). The CNF, in this order: `¬x_{a+1} ∨ ¬x_{b+1}` for every
incompatible pair `a < b` (lexicographic), then `⋁_{v ∈ t} ¬x_{v+1}` for each forbidden set `t` (in the order
given), then `sinzAtLeast` with base `n`. If the CNF is unsatisfiable, every pairwise compatible set of
vertices containing no forbidden set has fewer than `k` elements (`card_lt_of_unsat`). -/

/-- Selector literals `x₁ … xₙ`. -/
def selectors (n : ℕ) : List ℕ := (List.range n).map (fun v => pl (v + 1))

/-- `¬x_{a+1} ∨ ¬x_{b+1}` for every incompatible pair `a < b < n`, in lexicographic order. -/
def nonEdgeClauses (n : ℕ) (compat : ℕ → ℕ → Bool) : List (List ℕ) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (fun b => decide (a < b) && !compat a b)).map fun b => [nl (a + 1), nl (b + 1)]

/-- One clause per forbidden set. -/
def forbClauses (forb : List (List ℕ)) : List (List ℕ) := forb.map (fun t => t.map (fun v => nl (v + 1)))

/-- The CNF "at least `k` pairwise compatible vertices, none of the forbidden sets". -/
def familyCNF (n k : ℕ) (compat : ℕ → ℕ → Bool) (forb : List (List ℕ)) : List (List ℕ) :=
  nonEdgeClauses n compat ++ forbClauses forb ++ sinzAtLeast (selectors n) k n

theorem varsLe_nonEdge (n : ℕ) (compat : ℕ → ℕ → Bool) : VarsLe (nonEdgeClauses n compat) n := by
  intro c hc l hl
  simp only [nonEdgeClauses, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hc
  obtain ⟨a, ha, b, ⟨hb, -⟩, rfl⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> unfold nl <;> omega

theorem varsLe_forb {n : ℕ} {forb : List (List ℕ)} (hfr : ∀ t ∈ forb, ∀ v ∈ t, v < n) :
    VarsLe (forbClauses forb) n := by
  intro c hc l hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
  have := hfr t ht v hv
  unfold nl
  omega

/-- A family satisfying the hypotheses gives a model of `familyCNF`. -/
theorem familyCNF_sat {n k : ℕ} {compat : ℕ → ℕ → Bool} {forb : List (List ℕ)} (S : Finset ℕ)
    (hS : ∀ v ∈ S, v < n) (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → compat a b = true)
    (hfr : ∀ t ∈ forb, ∀ v ∈ t, v < n) (hf : ∀ t ∈ forb, ∃ v ∈ t, v ∉ S) (hk : k ≤ S.card) :
    ∃ τ, CnfSat τ (familyCNF n k compat forb) := by
  let τ0 : ℕ → Bool := fun v => decide (1 ≤ v ∧ v - 1 ∈ S)
  have hτ0 : ∀ v, τ0 (v + 1) = decide (v ∈ S) := by
    intro v
    show decide (1 ≤ v + 1 ∧ v + 1 - 1 ∈ S) = decide (v ∈ S)
    simp
  have hcnt : cnt τ0 (selectors n) (selectors n).length = S.card := by
    have hlen : (selectors n).length = n := by simp [selectors]
    rw [hlen]
    unfold selectors
    rw [cnt_selectors]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, hτ0, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hS v h, h⟩⟩
  obtain ⟨τ, hagree, hsat⟩ := sinzAtLeast_extend (xs := selectors n) (k := k) (base := n) τ0
    (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_range] at hv
      unfold pl
      omega)
    (by rw [hcnt]; exact hk)
  refine ⟨τ, ?_⟩
  unfold familyCNF
  rw [cnfSat_append, cnfSat_append]
  refine ⟨⟨?_, ?_⟩, hsat⟩
  · rw [cnfSat_congr (varsLe_nonEdge n compat) hagree]
    intro c hcl
    simp only [nonEdgeClauses, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcl
    obtain ⟨a, ha, b, ⟨hb, hab, hcomp⟩, rfl⟩ := hcl
    apply sat2
    rw [litVal_nl, litVal_nl, hτ0, hτ0]
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · have := hc a haS b hbS hab
        rw [hcomp] at this
        exact absurd this (by decide)
      · right; simp [hbS]
    · left; simp [haS]
  · rw [cnfSat_congr (varsLe_forb hfr) hagree]
    intro c hcl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hcl
    obtain ⟨v, hv, hvS⟩ := hf t ht
    refine ⟨nl (v + 1), List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
    rw [litVal_nl, hτ0]
    simp [hvS]

/-- **The bridge theorem.** If `familyCNF n k compat forb` is unsatisfiable (for instance, accepted by an LRAT
checker), every set of vertices `< n` that is pairwise compatible and contains none of the forbidden sets has
fewer than `k` elements. -/
theorem card_lt_of_unsat {n k : ℕ} {compat : ℕ → ℕ → Bool} {forb : List (List ℕ)}
    (hU : Unsat (familyCNF n k compat forb)) (hfr : ∀ t ∈ forb, ∀ v ∈ t, v < n) (S : Finset ℕ)
    (hS : ∀ v ∈ S, v < n) (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → compat a b = true)
    (hf : ∀ t ∈ forb, ∃ v ∈ t, v ∉ S) : S.card < k := by
  by_contra hk
  have hk' : k ≤ S.card := by omega
  obtain ⟨τ, hτ⟩ := familyCNF_sat (n := n) (k := k) (compat := compat) (forb := forb) S hS hc hfr hf hk'
  exact hU τ hτ


/-! ## 6. Symmetry

* `code τ vs`: the bits of `τ` on `vs` as a binary number, first variable most significant; comparing codes is
  the lexicographic order with false < true.
* `exists_lexLeader` (**coverage without counting**): among the assignments with a property `P`, one of
  least code is at most its image under every map that preserves `P`. No group structure and no orbit count is
  needed.
* `lexChain vs img ebase`: the clauses of `x|vs ≤_lex (x∘π)|vs` in the format of `tools/sat/symcheck_cnf.py`;
  `lexChain_extend`, and `lexChains` / `lexChains_extend` for several generators.
* `permA img τ` (the assignment `x ∘ π` for a map `img` from variables to literals), `mapLit`, `symOK F img` (a
  kernel-checkable test that `img` maps every clause of `F` onto a superset of a clause of `F`), `cnfSat_permA`,
  `cnt_permA`.
* `of_orbit_reps` (as in CertCheck), `first_hit_split` (orbit splits from a checkable certificate) and
  `forbidden_image` (images of a non-realisable set are forbidden). -/

/-- The assignment `x ∘ π`: variable `v` takes the value of the literal `img v`. -/
def permA (img : ℕ → ℕ) (τ : ℕ → Bool) : ℕ → Bool := fun v => litVal τ (img v)

/-- The image of a literal under `img`. -/
def mapLit (img : ℕ → ℕ) (l : ℕ) : ℕ := if l % 2 = 0 then img (l / 2) else compl (img (l / 2))

theorem litVal_mapLit (τ : ℕ → Bool) (img : ℕ → ℕ) (l : ℕ) :
    litVal τ (mapLit img l) = litVal (permA img τ) l := by
  unfold mapLit
  by_cases h : l % 2 = 0
  · rw [if_pos h]
    unfold litVal permA
    rw [if_pos h]
    rfl
  · rw [if_neg h, litVal_compl]
    conv_rhs => unfold litVal
    rw [if_neg h]
    rfl

/-- `img` maps every clause of `F` onto a superset of some clause of `F` (checked by the kernel). -/
def symOK (F : List (List ℕ)) (img : ℕ → ℕ) : Bool :=
  F.all fun c => F.any fun c' => c'.all fun l => (c.map (mapLit img)).contains l

/-- A map that passes `symOK F img` preserves the models of `F`: if `τ` satisfies `F`, so does `permA img τ`. -/
theorem cnfSat_permA {F : List (List ℕ)} {img : ℕ → ℕ} {τ : ℕ → Bool} (h : symOK F img = true)
    (hs : CnfSat τ F) : CnfSat (permA img τ) F := by
  intro c hc
  unfold symOK at h
  have h1 := List.all_eq_true.1 h c hc
  obtain ⟨c', hc', hsub⟩ := List.any_eq_true.1 h1
  obtain ⟨l, hl, hv⟩ := hs c' hc'
  have hl' := List.all_eq_true.1 hsub l hl
  simp only [List.contains_iff_mem, List.mem_map] at hl'
  obtain ⟨l0, hl0, rfl⟩ := hl'
  exact ⟨l0, hl0, by rw [← litVal_mapLit]; exact hv⟩

/-- `cnt` over the whole list is a `countP`. -/
theorem cnt_eq_countP (τ : ℕ → Bool) (xs : List ℕ) : ∀ i, i ≤ xs.length →
    cnt τ xs i = (xs.take i).countP (fun l => litVal τ l)
  | 0, _ => by simp [cnt]
  | i + 1, h => by
    rw [cnt_succ, cnt_eq_countP τ xs i (by omega), List.take_add_one, List.countP_append]
    have hi : i < xs.length := by omega
    rw [List.getElem?_eq_getElem hi]
    have hv : (inp xs (i + 1)).val τ = litVal τ xs[i] := by
      unfold inp
      rw [if_pos ⟨by omega, h⟩]
      simp only [ELit.val_lit, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ hi]
    rw [hv]
    simp [List.countP_cons]

/-- A symmetry that permutes the counted literals preserves the count. -/
theorem cnt_permA {xs : List ℕ} {img : ℕ → ℕ} (hperm : (xs.map (mapLit img)).Perm xs) (τ : ℕ → Bool) :
    cnt (permA img τ) xs xs.length = cnt τ xs xs.length := by
  rw [cnt_eq_countP _ _ _ le_rfl, cnt_eq_countP _ _ _ le_rfl]
  try simp only [List.take_length]
  have : xs.countP (fun l => litVal (permA img τ) l) = (xs.map (mapLit img)).countP (fun l => litVal τ l) := by
    rw [List.countP_map]
    congr 1
    funext l
    simp [Function.comp, litVal_mapLit]
  rw [this, hperm.countP_eq]

/-- The code of `τ` on `vs`. -/
def code (τ : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | v :: vs => (if τ v = true then 2 ^ vs.length else 0) + code τ vs

theorem code_lt (τ : ℕ → Bool) : ∀ vs : List ℕ, code τ vs < 2 ^ vs.length
  | [] => by simp [code]
  | v :: vs => by
    have := code_lt τ vs
    simp only [code, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem code_congr {τ τ' : ℕ → Bool} : ∀ {vs : List ℕ}, (∀ v ∈ vs, τ v = τ' v) → code τ vs = code τ' vs
  | [], _ => rfl
  | v :: vs, h => by
    simp only [code]
    rw [h v List.mem_cons_self, code_congr (fun w hw => h w (List.mem_cons_of_mem _ hw))]

/-- At the first difference the smaller code has `false`. -/
theorem code_lt_of_diff (τ τ' : ℕ → Bool) : ∀ (vs : List ℕ) (q : ℕ), q < vs.length →
    (∀ q' < q, τ (vs.getD q' 0) = τ' (vs.getD q' 0)) → τ (vs.getD q 0) = false → τ' (vs.getD q 0) = true →
    code τ vs < code τ' vs
  | [], q, hq, _, _, _ => by simp at hq
  | v :: vs, 0, _, _, h1, h2 => by
    simp only [List.getD_cons_zero] at h1 h2
    simp only [code, h1, h2]
    have := code_lt τ vs
    simp
    omega
  | v :: vs, q + 1, hq, heq, h1, h2 => by
    have hv := heq 0 (by omega)
    simp only [List.getD_cons_zero] at hv
    have ih := code_lt_of_diff τ τ' vs q (by simpa using hq)
      (fun q' hq' => by simpa using heq (q' + 1) (by omega)) (by simpa using h1) (by simpa using h2)
    simp only [code, hv]
    omega

/-- **Lex-leader coverage.** Proved from the least code, not from counting representatives. -/
theorem exists_lexLeader {P : (ℕ → Bool) → Prop} (vs : List ℕ) (syms : List ((ℕ → Bool) → ℕ → Bool))
    (hinv : ∀ σ ∈ syms, ∀ τ, P τ → P (σ τ)) {τ0 : ℕ → Bool} (h0 : P τ0) :
    ∃ τ, P τ ∧ ∀ σ ∈ syms, code τ vs ≤ code (σ τ) vs := by
  classical
  have hex : ∃ c, ∃ τ, P τ ∧ code τ vs = c := ⟨_, τ0, h0, rfl⟩
  obtain ⟨τ, hτ, hc⟩ := Nat.find_spec hex
  refine ⟨τ, hτ, fun σ hσ => ?_⟩
  rw [hc]
  exact Nat.find_min' hex ⟨σ τ, hinv σ hσ τ hτ, rfl⟩

/-- `e_q`, "the first `q` positions agree"; `e_0` is TRUE. -/
def chainE (ebase q : ℕ) : ELit := if q = 0 then ELit.tt else ELit.lit (pl (ebase + q - 1))

/-- The lex-leader chain `x|vs ≤_lex (x∘π)|vs` (the clauses and order of `tools/sat/symcheck_cnf.py`). -/
def lexChainE (vs : List ℕ) (img : ℕ → ℕ) (ebase : ℕ) : List (List ELit) :=
  (List.range vs.length).flatMap fun q =>
    [[(chainE ebase q).neg, ELit.lit (nl (vs.getD q 0)), ELit.lit (img (vs.getD q 0))]] ++
    (if q + 1 < vs.length then
      [[(chainE ebase q).neg, ELit.lit (nl (vs.getD q 0)), ELit.lit (compl (img (vs.getD q 0))),
          chainE ebase (q + 1)],
        [(chainE ebase q).neg, ELit.lit (pl (vs.getD q 0)), ELit.lit (img (vs.getD q 0)), chainE ebase (q + 1)]]
     else [])

/-- The clauses of the lex-leader chain `x|vs ≤_lex (x∘π)|vs` (`lexChainE` with the constants removed by `build`). -/
def lexChain (vs : List ℕ) (img : ℕ → ℕ) (ebase : ℕ) : List (List ℕ) := build (lexChainE vs img ebase)

/-- The first `q` positions agree. -/
def PEq (τ : ℕ → Bool) (vs : List ℕ) (img : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ q' < q, τ (vs.getD q' 0) = litVal τ (img (vs.getD q' 0))

instance (τ : ℕ → Bool) (vs : List ℕ) (img : ℕ → ℕ) (q : ℕ) : Decidable (PEq τ vs img q) := by
  unfold PEq; infer_instance

theorem lexChain_sound {τ : ℕ → Bool} {vs : List ℕ} {img : ℕ → ℕ} {ebase : ℕ}
    (hcode : code τ vs ≤ code (permA img τ) vs)
    (he : ∀ q, 1 ≤ q → q < vs.length → τ (ebase + q - 1) = decide (PEq τ vs img q)) :
    CnfSat τ (lexChain vs img ebase) := by
  classical
  have hE : ∀ q, q < vs.length → (chainE ebase q).val τ = decide (PEq τ vs img q) := by
    intro q hq
    unfold chainE
    split_ifs with h0
    · subst h0
      simp [PEq]
    · simp only [ELit.val_lit, litVal_pl]
      exact he q (by omega) hq
  apply build_sound
  intro c hc
  simp only [lexChainE, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton] at hc
  obtain ⟨q, hq, hc⟩ := hc
  by_cases hpe : PEq τ vs img q
  · have hEq : (chainE ebase q).neg.val τ = false := by simp [hE q hq, hpe]
    rcases hc with rfl | hc
    · -- C1: x → y under equal prefixes
      cases hx : τ (vs.getD q 0)
      · exact ⟨ELit.lit (nl (vs.getD q 0)), by simp, by rw [ELit.val_lit, litVal_nl, hx]; rfl⟩
      · cases hy : litVal τ (img (vs.getD q 0))
        · exfalso
          have := code_lt_of_diff (permA img τ) τ vs q hq (fun q' hq' => (hpe q' hq').symm)
            (by show litVal τ (img (vs.getD q 0)) = false; exact hy) hx
          omega
        · exact ⟨ELit.lit (img (vs.getD q 0)), by simp, by rw [ELit.val_lit]; exact hy⟩
    · split_ifs at hc with hq1
      · have hE1 := hE (q + 1) hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · cases hx : τ (vs.getD q 0)
          · exact ⟨ELit.lit (nl (vs.getD q 0)), by simp, by rw [ELit.val_lit, litVal_nl, hx]; rfl⟩
          · cases hy : litVal τ (img (vs.getD q 0))
            · exact ⟨ELit.lit (compl (img (vs.getD q 0))), by simp, by rw [ELit.val_lit, litVal_compl, hy]; rfl⟩
            · refine ⟨chainE ebase (q + 1), by simp, ?_⟩
              rw [hE1]
              simp only [decide_eq_true_eq]
              intro q' hq'
              rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with h | rfl
              · exact hpe q' h
              · rw [hx, hy]
        · cases hx : τ (vs.getD q 0)
          · cases hy : litVal τ (img (vs.getD q 0))
            · refine ⟨chainE ebase (q + 1), by simp, ?_⟩
              rw [hE1]
              simp only [decide_eq_true_eq]
              intro q' hq'
              rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with h | rfl
              · exact hpe q' h
              · rw [hx, hy]
            · exact ⟨ELit.lit (img (vs.getD q 0)), by simp, by rw [ELit.val_lit]; exact hy⟩
          · exact ⟨ELit.lit (pl (vs.getD q 0)), by simp, by rw [ELit.val_lit, litVal_pl, hx]⟩
      · simp at hc
  · have hEq : (chainE ebase q).neg.val τ = true := by simp [hE q hq, hpe]
    rcases hc with rfl | hc
    · exact ⟨_, by simp, hEq⟩
    · split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨_, by simp, hEq⟩
      · simp at hc

/-- The variables of a lex chain are those of `vs`, their images, and `ebase … ebase + |vs| - 2`. -/
theorem lexChain_vars {vs : List ℕ} {img : ℕ → ℕ} {ebase : ℕ} :
    ∀ c ∈ lexChain vs img ebase, ∀ l ∈ c, (∃ v ∈ vs, l / 2 = v ∨ l / 2 = img v / 2) ∨
      (ebase ≤ l / 2 ∧ l / 2 + 1 < ebase + vs.length) := by
  intro c hc l hl
  unfold lexChain build at hc
  obtain ⟨ce, hce, hf⟩ := List.mem_filterMap.1 hc
  obtain ⟨c'', hf2, rfl⟩ := Option.map_eq_some_iff.1 hf
  unfold fold at hf2
  split_ifs at hf2
  have hc'' : c'' = litsOf ce := (Option.some.inj hf2).symm
  subst hc''
  have hl' := mem_litsOf.1 (mem_dedupL.1 hl)
  simp only [lexChainE, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_singleton] at hce
  obtain ⟨q, hq, hce⟩ := hce
  have hv : vs.getD q 0 ∈ vs := by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _
  have hchain : ∀ q', q' ≤ q + 1 → q' < vs.length → ∀ e ∈ [chainE ebase q', (chainE ebase q').neg],
      e = ELit.lit l → ebase ≤ l / 2 ∧ l / 2 + 1 < ebase + vs.length := by
    intro q' hq' hq'l e he hel
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    unfold chainE at he
    split_ifs at he with h0
    · rcases he with rfl | rfl <;> simp [ELit.neg] at hel
    · rcases he with rfl | rfl
      · simp only [ELit.lit.injEq] at hel
        subst hel
        unfold pl
        omega
      · simp only [ELit.neg, ELit.lit.injEq, compl_pl] at hel
        subst hel
        unfold nl
        omega
  rcases hce with rfl | hce
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with h | h | h
    · exact Or.inr (hchain q (by omega) hq _ (by simp) h.symm)
    · simp only [ELit.lit.injEq] at h
      subst h
      exact Or.inl ⟨_, hv, Or.inl (by unfold nl; omega)⟩
    · simp only [ELit.lit.injEq] at h
      subst h
      exact Or.inl ⟨_, hv, Or.inr rfl⟩
  · split_ifs at hce with hq1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      · rcases hl' with h | h | h | h
        · exact Or.inr (hchain q (by omega) hq _ (by simp) h.symm)
        · simp only [ELit.lit.injEq] at h; subst h
          exact Or.inl ⟨_, hv, Or.inl (by unfold nl; omega)⟩
        · simp only [ELit.lit.injEq] at h; subst h
          refine Or.inl ⟨_, hv, Or.inr ?_⟩
          unfold compl; split_ifs <;> omega
        · exact Or.inr (hchain (q + 1) le_rfl hq1 _ (by simp) h.symm)
      · rcases hl' with h | h | h | h
        · exact Or.inr (hchain q (by omega) hq _ (by simp) h.symm)
        · simp only [ELit.lit.injEq] at h; subst h
          exact Or.inl ⟨_, hv, Or.inl (by unfold pl; omega)⟩
        · simp only [ELit.lit.injEq] at h; subst h
          exact Or.inl ⟨_, hv, Or.inr rfl⟩
        · exact Or.inr (hchain (q + 1) le_rfl hq1 _ (by simp) h.symm)
    · simp at hce

/-- **Extension theorem for one chain**: if `τ0|vs ≤_lex (τ0∘π)|vs`, the chain variables (from `ebase`) can be set so
that every chain clause holds; variables below `ebase` keep their values. -/
theorem lexChain_extend (vs : List ℕ) (img : ℕ → ℕ) (ebase : ℕ) (τ0 : ℕ → Bool)
    (hvs : ∀ v ∈ vs, v < ebase) (himg : ∀ v ∈ vs, img v / 2 < ebase)
    (hle : code τ0 vs ≤ code (permA img τ0) vs) :
    ∃ τ : ℕ → Bool, (∀ v < ebase, τ v = τ0 v) ∧ CnfSat τ (lexChain vs img ebase) := by
  classical
  let valid : ℕ → Prop := fun q => 1 ≤ q ∧ q < vs.length
  let lay : ℕ → ℕ := fun q => ebase + q - 1
  let val : ℕ → Bool := fun q => decide (PEq τ0 vs img q)
  have hlow : ∀ v < ebase, extend valid lay val τ0 v = τ0 v := by
    intro v hv
    apply extend_other
    intro q hq hqv
    have : ebase ≤ lay q := by show ebase ≤ ebase + q - 1; have := hq.1; omega
    omega
  refine ⟨extend valid lay val τ0, hlow, ?_⟩
  have hx : ∀ v ∈ vs, extend valid lay val τ0 v = τ0 v := fun v hv => hlow v (hvs v hv)
  have hy : ∀ v ∈ vs, litVal (extend valid lay val τ0) (img v) = litVal τ0 (img v) :=
    fun v hv => litVal_congr (hlow _ (himg v hv))
  have hpe : ∀ q, q ≤ vs.length → (PEq (extend valid lay val τ0) vs img q ↔ PEq τ0 vs img q) := by
    intro q hq
    unfold PEq
    have hm : ∀ q', q' < q → vs.getD q' 0 ∈ vs := fun q' hq' => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    constructor
    · intro h q' hq'
      rw [← hx _ (hm q' hq'), ← hy _ (hm q' hq')]
      exact h q' hq'
    · intro h q' hq'
      rw [hx _ (hm q' hq'), hy _ (hm q' hq')]
      exact h q' hq'
  apply lexChain_sound
  · rw [code_congr hx, code_congr (τ := permA img (extend valid lay val τ0)) (τ' := permA img τ0)
      (fun v hv => hy v hv)]
    exact hle
  · intro q h1 h2
    show extend valid lay val τ0 (lay q) = _
    rw [extend_lay (fun a b ha hb hab => by simp only [lay] at hab; have := ha.1; have := hb.1; omega) ⟨h1, h2⟩]
    simp only [val]
    rw [decide_eq_decide]
    exact (hpe q h2.le).symm

/-- Chains for several generators, each with its own block of auxiliary variables (the order of `tools/sat/symcheck_cnf.py`). -/
def lexChains (vs : List ℕ) : List (ℕ → ℕ) → ℕ → List (List ℕ)
  | [], _ => []
  | img :: imgs, ebase => lexChain vs img ebase ++ lexChains vs imgs (ebase + (vs.length - 1))

/-- **Extension theorem for several chains.** -/
theorem lexChains_extend (vs : List ℕ) : ∀ (imgs : List (ℕ → ℕ)) (ebase : ℕ) (τ0 : ℕ → Bool),
    (∀ v ∈ vs, v < ebase) → (∀ img ∈ imgs, ∀ v ∈ vs, img v / 2 < ebase) →
    (∀ img ∈ imgs, code τ0 vs ≤ code (permA img τ0) vs) →
    ∃ τ : ℕ → Bool, (∀ v < ebase, τ v = τ0 v) ∧ CnfSat τ (lexChains vs imgs ebase)
  | [], ebase, τ0, _, _, _ => ⟨τ0, fun _ _ => rfl, by intro c hc; simp [lexChains] at hc⟩
  | img :: imgs, ebase, τ0, hvs, himg, hle => by
    obtain ⟨τ1, h1, hs1⟩ := lexChain_extend vs img ebase τ0 hvs (himg img List.mem_cons_self)
      (hle img List.mem_cons_self)
    have hagree : ∀ v ∈ vs, τ1 v = τ0 v := fun v hv => h1 v (hvs v hv)
    obtain ⟨τ2, h2, hs2⟩ := lexChains_extend vs imgs (ebase + (vs.length - 1)) τ1
      (fun v hv => by have := hvs v hv; omega)
      (fun img' hi v hv => by have := himg img' (List.mem_cons_of_mem _ hi) v hv; omega)
      (fun img' hi => by
        rw [code_congr hagree, code_congr (τ := permA img' τ1) (τ' := permA img' τ0)
          (fun v hv => litVal_congr (h1 _ (himg img' (List.mem_cons_of_mem _ hi) v hv)))]
        exact hle img' (List.mem_cons_of_mem _ hi))
    refine ⟨τ2, fun v hv => by rw [h2 v (by omega), h1 v hv], ?_⟩
    unfold lexChains
    rw [cnfSat_append]
    refine ⟨?_, hs2⟩
    intro c hc
    obtain ⟨l, hl, hv⟩ := hs1 c hc
    refine ⟨l, hl, ?_⟩
    have hlt : l / 2 < ebase + (vs.length - 1) := by
      rcases lexChain_vars c hc l hl with ⟨v, hv', h | h⟩ | ⟨h1', h2'⟩
      · have := hvs v hv'; omega
      · have := himg img List.mem_cons_self v hv'; omega
      · omega
    rw [litVal_congr (h2 _ hlt)]
    exact hv

/-- The variables of `lexChains`: those of `vs`, their images, or at least `ebase`. -/
theorem lexChains_vars (vs : List ℕ) : ∀ (imgs : List (ℕ → ℕ)) (ebase : ℕ), ∀ c ∈ lexChains vs imgs ebase,
    ∀ l ∈ c, (∃ img ∈ imgs, ∃ v ∈ vs, l / 2 = v ∨ l / 2 = img v / 2) ∨ ebase ≤ l / 2
  | [], _ => by intro c hc; simp [lexChains] at hc
  | img :: imgs, ebase => by
    intro c hc l hl
    unfold lexChains at hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases lexChain_vars c hc l hl with ⟨v, hv, h⟩ | ⟨h1, -⟩
      · exact Or.inl ⟨img, List.mem_cons_self, v, hv, h⟩
      · exact Or.inr h1
    · rcases lexChains_vars vs imgs _ c hc l hl with ⟨img', hi, v, hv, h⟩ | h
      · exact Or.inl ⟨img', List.mem_cons_of_mem _ hi, v, hv, h⟩
      · exact Or.inr (by omega)

/-- `CnfSat` depends only on the variables that occur. -/
theorem cnfSat_congr_on {τ τ' : ℕ → Bool} {F : List (List ℕ)} (S : ℕ → Prop) (hF : ∀ c ∈ F, ∀ l ∈ c, S (l / 2))
    (h : ∀ v, S v → τ v = τ' v) (hs : CnfSat τ' F) : CnfSat τ F := by
  intro c hc
  obtain ⟨l, hl, hv⟩ := hs c hc
  exact ⟨l, hl, by rw [litVal_congr (h _ (hF c hc l hl))]; exact hv⟩

/-- Sinz's registers lie in `base + 1 … base + (n - 1) K` (the counter's top variable); every other variable keeps its value. -/
theorem sinzAtMost_extend' {ys : List ℕ} {K base : ℕ} (τ0 : ℕ → Bool) (hvars : ∀ y ∈ ys, y / 2 ≤ base)
    (hle : cnt τ0 ys ys.length ≤ K) :
    ∃ τ : ℕ → Bool, (∀ v, v ≤ base ∨ base + (ys.length - 1) * K < v → τ v = τ0 v) ∧
      CnfSat τ (sinzAtMost ys K base) := by
  let valid : ℕ × ℕ → Prop := fun p => 1 ≤ p.1 ∧ p.1 + 1 ≤ ys.length ∧ 1 ≤ p.2 ∧ p.2 ≤ K
  let lay : ℕ × ℕ → ℕ := fun p => sinzVar K base p.1 p.2
  let val : ℕ × ℕ → Bool := fun p => decide (p.2 ≤ cnt τ0 ys p.1)
  have hrange : ∀ p, valid p → base < lay p ∧ lay p ≤ base + (ys.length - 1) * K := by
    intro p hp
    have h1 : (p.1 - 1) * K + K ≤ (ys.length - 1) * K := by
      have : (p.1 - 1) * K + K = p.1 * K := by
        rw [← Nat.succ_mul]; congr 1; have := hp.1; omega
      rw [this]
      exact Nat.mul_le_mul_right _ (by have := hp.2.1; omega)
    have := hp.2.2.1
    have := hp.2.2.2
    show base < base + (p.1 - 1) * K + p.2 ∧ base + (p.1 - 1) * K + p.2 ≤ base + (ys.length - 1) * K
    omega
  have hother : ∀ v, v ≤ base ∨ base + (ys.length - 1) * K < v → extend valid lay val τ0 v = τ0 v := by
    intro v hv
    apply extend_other
    intro p hp hpv
    have := hrange p hp
    omega
  refine ⟨extend valid lay val τ0, hother, ?_⟩
  have hagree : ∀ y ∈ ys, litVal (extend valid lay val τ0) y = litVal τ0 y :=
    fun y hy => litVal_congr (hother _ (Or.inl (hvars y hy)))
  have hcnt : ∀ i, cnt (extend valid lay val τ0) ys i = cnt τ0 ys i := cnt_congr hagree
  unfold sinzAtMost
  split_ifs with hK hn
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    apply sat1
    rw [litVal_compl, hagree y hy]
    subst hK
    have hyf : litVal τ0 y = false := by
      cases hv : litVal τ0 y
      · rfl
      · exfalso
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
        have hpos : 1 ≤ cnt τ0 ys (idx + 1) := by
          rw [cnt_succ]
          have : (inp ys (idx + 1)).val τ0 = true := by
            unfold inp
            rw [if_pos ⟨by omega, by omega⟩]
            simp only [ELit.val_lit, Nat.add_sub_cancel]
            rw [List.getD_eq_getElem _ _ hidx]
            exact hv
          simp [this]
        have := cnt_mono τ0 ys (show idx + 1 ≤ ys.length by omega)
        omega
    simp [hyf]
  · intro c hc; simp at hc
  · apply sinzGen_sound (by omega) (by omega)
    · intro i j h1 h2 h3 h4
      show extend valid lay val τ0 (lay (i, j)) = _
      rw [extend_lay (fun p q hp hq hpq => ?_) ⟨h1, h2, h3, h4⟩, hcnt]
      obtain ⟨e1, e2⟩ := sinzVar_inj (by omega) hp.1 hq.1 hp.2.2.1 hq.2.2.1 hp.2.2.2 hq.2.2.2 hpq
      exact Prod.ext e1 e2
    · rw [hcnt]; exact hle

/-- The selector model of a vertex set. -/
def selModel (S : Finset ℕ) : ℕ → Bool := fun v => decide (1 ≤ v ∧ v - 1 ∈ S)

theorem selModel_succ (S : Finset ℕ) (v : ℕ) : selModel S (v + 1) = decide (v ∈ S) := by
  simp [selModel]

theorem selModel_spec {n : ℕ} {compat : ℕ → ℕ → Bool} {forb : List (List ℕ)} {S : Finset ℕ}
    (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → compat a b = true) (hf : ∀ t ∈ forb, ∃ v ∈ t, v ∉ S) :
    CnfSat (selModel S) (nonEdgeClauses n compat ++ forbClauses forb) := by
  rw [cnfSat_append]
  constructor
  · intro c hcl
    simp only [nonEdgeClauses, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcl
    obtain ⟨a, ha, b, ⟨hb, hab, hcomp⟩, rfl⟩ := hcl
    apply sat2
    rw [litVal_nl, litVal_nl, selModel_succ, selModel_succ]
    by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · have := hc a haS b hbS hab
        rw [hcomp] at this
        exact absurd this (by decide)
      · right; simp [hbS]
    · left; simp [haS]
  · intro c hcl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hcl
    obtain ⟨v, hv, hvS⟩ := hf t ht
    refine ⟨nl (v + 1), List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
    rw [litVal_nl, selModel_succ]
    simp [hvS]

theorem selModel_cnt {n : ℕ} {S : Finset ℕ} (hS : ∀ v ∈ S, v < n) :
    cnt (selModel S) (selectors n) (selectors n).length = S.card := by
  have hlen : (selectors n).length = n := by simp [selectors]
  rw [hlen]
  unfold selectors
  rw [cnt_selectors]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_range, selModel_succ, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hS v h, h⟩⟩

/-- **The bridge theorem with symmetry breaking.** If `familyCNF` together with lex-leader chains for the maps
`imgs` (over the selector variables `vs`, auxiliary variables from `ebase`) is unsatisfiable, the conclusion of
`card_lt_of_unsat` holds, provided each map preserves the non-edge and forbidden clauses (`symOK`, kernel-checked)
and permutes the selector literals. -/
theorem card_lt_of_unsat_lex {n k : ℕ} {compat : ℕ → ℕ → Bool} {forb : List (List ℕ)} {vs : List ℕ}
    {imgs : List (ℕ → ℕ)} {ebase : ℕ}
    (hU : Unsat (familyCNF n k compat forb ++ lexChains vs imgs ebase))
    (hfr : ∀ t ∈ forb, ∀ v ∈ t, v < n) (hvs : ∀ v ∈ vs, v ≤ n) (hebase : n + (n - 1) * (n - k) < ebase)
    (himg : ∀ img ∈ imgs, ∀ v ∈ vs, img v / 2 ≤ n)
    (hsym : ∀ img ∈ imgs, symOK (nonEdgeClauses n compat ++ forbClauses forb) img = true)
    (hperm : ∀ img ∈ imgs, ((selectors n).map (mapLit img)).Perm (selectors n))
    (S : Finset ℕ) (hS : ∀ v ∈ S, v < n) (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → compat a b = true)
    (hf : ∀ t ∈ forb, ∃ v ∈ t, v ∉ S) : S.card < k := by
  by_contra hk
  simp only [not_lt] at hk
  let spec := nonEdgeClauses n compat ++ forbClauses forb
  let P : (ℕ → Bool) → Prop := fun τ => CnfSat τ spec ∧ k ≤ cnt τ (selectors n) (selectors n).length
  have hP0 : P (selModel S) := ⟨selModel_spec hc hf, by rw [selModel_cnt hS]; exact hk⟩
  obtain ⟨τ1, ⟨hs1, hk1⟩, hlex⟩ := exists_lexLeader (P := P) vs (imgs.map permA)
    (by
      intro σ hσ τ hτ
      obtain ⟨img, hi, rfl⟩ := List.mem_map.1 hσ
      exact ⟨cnfSat_permA (hsym img hi) hτ.1, by rw [cnt_permA (hperm img hi)]; exact hτ.2⟩) hP0
  obtain ⟨τ2, h2, hs2⟩ := lexChains_extend vs imgs ebase τ1
    (fun v hv => by have := hvs v hv; have := Nat.zero_le ((n - 1) * (n - k)); omega)
    (fun img hi v hv => by have := himg img hi v hv; have := Nat.zero_le ((n - 1) * (n - k)); omega)
    (fun img hi => hlex _ (List.mem_map.2 ⟨img, hi, rfl⟩))
  have hsel : ∀ x ∈ selectors n, x / 2 ≤ n := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    simp only [List.mem_range] at hv
    unfold pl
    omega
  have h21 : ∀ v ≤ n, τ2 v = τ1 v := fun v hv => h2 v (by have := Nat.zero_le ((n - 1) * (n - k)); omega)
  obtain ⟨τ3, h3, hs3⟩ := sinzAtMost_extend' (ys := (selectors n).map compl) (K := (selectors n).length - k)
    (base := n) τ2
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := hsel x hx
      unfold compl; split_ifs <;> omega)
    (by
      have e1 := cnt_map_compl τ2 (selectors n) (selectors n).length le_rfl
      have e2 : cnt τ2 (selectors n) (selectors n).length = cnt τ1 (selectors n) (selectors n).length :=
        cnt_congr (fun x hx => litVal_congr (h21 _ (hsel x hx))) _
      rw [List.length_map]
      omega)
  have hlen : (selectors n).length = n := by simp [selectors]
  have h31 : ∀ v ≤ n, τ3 v = τ1 v := fun v hv => by rw [h3 v (Or.inl hv), h21 v hv]
  apply hU τ3
  unfold familyCNF
  rw [cnfSat_append, cnfSat_append, cnfSat_append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hspec : CnfSat τ3 spec := cnfSat_congr_on (fun v => v ≤ n)
      (by
        intro c hc l hl
        rcases List.mem_append.1 hc with hc | hc
        · exact varsLe_nonEdge n compat c hc l hl
        · exact varsLe_forb hfr c hc l hl) (fun v hv => h31 v hv) hs1
    exact cnfSat_append.1 hspec
  · unfold sinzAtLeast
    rw [if_neg (by have := cnt_le τ1 (selectors n) (selectors n).length; omega)]
    exact hs3
  · rw [List.length_map, hlen] at h3
    apply cnfSat_congr_on (fun v => v ≤ n ∨ ebase ≤ v) _ _ hs2
    · intro c hc l hl
      rcases lexChains_vars vs imgs ebase c hc l hl with ⟨img, hi, v, hv, h | h⟩ | h
      · exact Or.inl (by have := hvs v hv; omega)
      · exact Or.inl (by have := himg img hi v hv; omega)
      · exact Or.inr h
    · intro v hv
      rcases hv with hv | hv
      · rw [h3 v (Or.inl hv)]
      · rw [h3 v (Or.inr (by omega))]

/-! ### Orbit splits and forbidden images -/

/-- The generic orbit-representative step (as `CertCheck.of_orbit_reps`). -/
theorem of_orbit_reps {α G : Type*} (act : G → α → α) (P R : α → Prop)
    (hinv : ∀ g x, P x → P (act g x)) (hcover : ∀ x, ∃ g r, R r ∧ act g r = x)
    (hreps : ∀ r, R r → P r) (x : α) : P x := by
  obtain ⟨g, r, hr, rfl⟩ := hcover x
  exact hinv g r (hreps r hr)

/-- **First-hit orbit split** (an orbit case split: "the family contains the representative of orbit
`i` and nothing from orbits `< i`"). The certificate: an orbit index `orb v` for each selector variable
`v ∈ vs`, a representative `rep i`, and for each `v` a symmetry `sym v` (variables to literals) that preserves
`P`, maps `rep (orb v)` to `v`, and maps each orbit into itself. All but `hinv` are finite checks. -/
theorem first_hit_split {P : (ℕ → Bool) → Prop} (vs : List ℕ) (orb rep : ℕ → ℕ) (sym : ℕ → ℕ → ℕ)
    (hinv : ∀ v ∈ vs, ∀ τ, P τ → P (permA (sym v) τ))
    (hrep : ∀ v ∈ vs, sym v (rep (orb v)) = pl v)
    (horb : ∀ v ∈ vs, ∀ u ∈ vs, ∃ w ∈ vs, sym v u = pl w ∧ orb w = orb u)
    (hcase : ∀ i τ, P τ → τ (rep i) = true → (∀ u ∈ vs, orb u < i → τ u = false) → False)
    (τ : ℕ → Bool) (hP : P τ) (hne : ∃ v ∈ vs, τ v = true) : False := by
  classical
  have hex : ∃ i, ∃ v ∈ vs, τ v = true ∧ orb v = i := by
    obtain ⟨v, hv, ht⟩ := hne
    exact ⟨_, v, hv, ht, rfl⟩
  obtain ⟨v, hv, ht, hi⟩ := Nat.find_spec hex
  apply hcase (Nat.find hex) (permA (sym v) τ) (hinv v hv τ hP)
  · show litVal τ (sym v (rep (Nat.find hex))) = true
    rw [← hi, hrep v hv, litVal_pl]
    exact ht
  · intro u hu hlt
    obtain ⟨w, hw, hsw, hwo⟩ := horb v hv u hu
    show litVal τ (sym v u) = false
    rw [hsw, litVal_pl]
    cases htw : τ w
    · rfl
    · exfalso
      have := Nat.find_min' hex ⟨w, hw, htw, rfl⟩
      omega

/-- **Forbidden images.** If `Good` is closed under subsets and `Good (B.image φ)` would give `Good B`, then a
`Good` set contains no image `B.image φ` of a set `B` that is not `Good`. (Each image clause of a learned core
is justified this way: realisability is hereditary and invariant under the symmetry.) -/
theorem forbidden_image {α : Type*} [DecidableEq α] (Good : Finset α → Prop)
    (hered : ∀ X Y, Y ⊆ X → Good X → Good Y) (B : Finset α) (φ : α → α)
    (hinv : Good (B.image φ) → Good B) (hB : ¬ Good B) (X : Finset α) (hX : Good X) : ¬ B.image φ ⊆ X :=
  fun hsub => hB (hinv (hered X _ hsub hX))

/-! ## 7. A down counter (at least `k`, one direction)

Registers `s(i, j)` (`1 ≤ i ≤ n`, `1 ≤ j ≤ min i k`) numbered row by row from `base`:
`s(i, j) = base + triT k (i - 1) + (j - 1)`. Clauses (through `build`, constants folded):
`¬s(i,j) ∨ S(i-1,j) ∨ xᵢ` and `¬s(i,j) ∨ S(i-1,j) ∨ S(i-1,j-1)` where `S(i, 0) = TRUE` and `S(i, j) = FALSE`
for `j > i` or `j > k`; then the unit `s(n, k)` (the empty clause if `k > n`). -/

/-- `Σ_{t=1}^{m} min t k`. -/
def triT (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => triT k m + min (m + 1) k

/-- Register `s(i, j)`. -/
def triVar (k base i j : ℕ) : ℕ := base + triT k (i - 1) + (j - 1)

/-- `S(i, j)` with the constants. -/
def triS (k base i j : ℕ) : ELit :=
  if j = 0 then ELit.tt else if i < j ∨ k < j then ELit.ff else ELit.lit (pl (triVar k base i j))

def seqDownE (xs : List ℕ) (k base : ℕ) : List (List ELit) :=
  (List.range xs.length).flatMap fun i0 => (List.range (min (i0 + 1) k)).flatMap fun j0 =>
    [[ELit.lit (nl (triVar k base (i0 + 1) (j0 + 1))), triS k base i0 (j0 + 1), ELit.lit (at1 xs (i0 + 1))],
     [ELit.lit (nl (triVar k base (i0 + 1) (j0 + 1))), triS k base i0 (j0 + 1), triS k base i0 j0]]

/-- The down counter's at-least-`k` encoding (`base` = the first register variable, `n + 1` there). -/
def seqAtLeastDown (xs : List ℕ) (k base : ℕ) : List (List ℕ) :=
  build (seqDownE xs k base) ++
    (if xs.length < k then [[]] else if k = 0 then [] else [[pl (triVar k base xs.length k)]])

/-! Helper lemmas for `seqAtLeastDown_extend`. -/

namespace SeqDown

theorem tri_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : triT k a ≤ triT k b := by
  induction h with
  | refl => exact le_rfl
  | @step b hb ih =>
    change triT k a ≤ triT k b + min (b + 1) k
    omega

theorem tri_step (k i : ℕ) (hi : 1 ≤ i) :
    triT k i = triT k (i - 1) + min i k := by
  have he : i = (i - 1) + 1 := by omega
  conv_lhs => rw [he]
  rw [triT]
  rw [← he]

theorem row_lt {k base i j i' j' : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ min i k) (hi : i < i') :
    triVar k base i j < triVar k base i' j' := by
  have hip : 1 ≤ i := by omega
  have hm := SeqDown.tri_mono k (show i ≤ i' - 1 by omega)
  have hs := SeqDown.tri_step k i hip
  unfold triVar
  omega

theorem tri_inj {k base i j i' j' : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ min i k)
    (hj' : 1 ≤ j') (hjk' : j' ≤ min i' k)
    (he : triVar k base i j = triVar k base i' j') : i = i' ∧ j = j' := by
  have hi : i = i' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := SeqDown.row_lt (base := base) hj hjk hlt (j' := j')
      omega
    · have := SeqDown.row_lt (base := base) hj' hjk' hgt (j' := j)
      omega
  subst i'
  unfold triVar at he
  exact ⟨rfl, by omega⟩

theorem s_val {τ : ℕ → Bool} {xs : List ℕ} {k base : ℕ}
    (hreg : ∀ i j, 1 ≤ i → i ≤ xs.length → 1 ≤ j → j ≤ min i k →
      τ (triVar k base i j) = decide (j ≤ cnt τ xs i))
    {i j : ℕ} (hi : i ≤ xs.length) (hj : j ≤ k) :
    (triS k base i j).val τ = decide (j ≤ cnt τ xs i) := by
  by_cases hz : j = 0
  · simp [triS, hz]
  by_cases hij : i < j
  · have hn : ¬ j ≤ cnt τ xs i := by have := cnt_le τ xs i; omega
    simp [triS, hz, hij, hn]
  · have hk : ¬ k < j := by omega
    have hr := hreg i j (by omega) hi (by omega) (by omega)
    simpa [triS, hz, hij, hk] using hr

theorem three {τ : ℕ → Bool} {a b c : ELit}
    (h : a.val τ = true ∨ b.val τ = true ∨ c.val τ = true) : ESat τ [a, b, c] := by
  rcases h with h | h | h
  · exact ⟨a, by simp, h⟩
  · exact ⟨b, by simp, h⟩
  · exact ⟨c, by simp, h⟩

theorem down_sound {τ : ℕ → Bool} {xs : List ℕ} {k base : ℕ}
    (hreg : ∀ i j, 1 ≤ i → i ≤ xs.length → 1 ≤ j → j ≤ min i k →
      τ (triVar k base i j) = decide (j ≤ cnt τ xs i)) :
    CnfSat τ (build (seqDownE xs k base)) := by
  apply build_sound
  intro c hc
  simp only [seqDownE, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨i, hi, j, hj, hc⟩ := hc
  have hcur := hreg (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
  have hprev := SeqDown.s_val hreg (i := i) (j := j + 1) (by omega) (by omega)
  have hprev' := SeqDown.s_val hreg (i := i) (j := j) (by omega) (by omega)
  have hstep := cnt_succ τ xs i
  have hinput := litVal_at1 (τ := τ) (xs := xs) (i := i + 1) (by omega) (by omega)
  by_cases hnow : j + 1 ≤ cnt τ xs (i + 1)
  · by_cases hbefore : j + 1 ≤ cnt τ xs i
    · rcases hc with rfl | rfl
      · apply SeqDown.three
        exact Or.inr (Or.inl (by rw [hprev]; simp [hbefore]))
      · apply SeqDown.three
        exact Or.inr (Or.inl (by rw [hprev]; simp [hbefore]))
    · have hx : (inp xs (i + 1)).val τ = true := by
        by_contra hx
        simp only [hx, if_false, Nat.add_zero] at hstep
        omega
      have hjprev : j ≤ cnt τ xs i := by
        simp only [hx, if_true] at hstep
        omega
      rcases hc with rfl | rfl
      · apply SeqDown.three
        exact Or.inr (Or.inr (by simpa only [ELit.val_lit, hinput] using hx))
      · apply SeqDown.three
        exact Or.inr (Or.inr (by rw [hprev']; simp [hjprev]))
  · rcases hc with rfl | rfl
    · apply SeqDown.three
      exact Or.inl (by simp [hcur, hnow])
    · apply SeqDown.three
      exact Or.inl (by simp [hcur, hnow])

end SeqDown

/-- **Extension theorem** (down counter). -/
theorem seqAtLeastDown_extend {xs : List ℕ} {k base : ℕ} (τ0 : ℕ → Bool) (hvars : ∀ x ∈ xs, x / 2 < base)
    (hk : k ≤ cnt τ0 xs xs.length) :
    ∃ τ : ℕ → Bool, (∀ v < base, τ v = τ0 v) ∧ CnfSat τ (seqAtLeastDown xs k base) := by
  let valid : ℕ × ℕ → Prop := fun p =>
    1 ≤ p.1 ∧ p.1 ≤ xs.length ∧ 1 ≤ p.2 ∧ p.2 ≤ min p.1 k
  let lay : ℕ × ℕ → ℕ := fun p => triVar k base p.1 p.2
  let val : ℕ × ℕ → Bool := fun p => decide (p.2 ≤ cnt τ0 xs p.1)
  let τ := extend valid lay val τ0
  have hagree : ∀ v < base, τ v = τ0 v := by
    intro v hv
    apply extend_other
    intro p hp he
    have hb : base ≤ lay p := by dsimp [lay, triVar]; omega
    omega
  have hinj : ∀ p q, valid p → valid q → lay p = lay q → p = q := by
    intro p q hp hq he
    have h := SeqDown.tri_inj hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2 he
    exact Prod.ext h.1 h.2
  have hcnt : ∀ i, cnt τ xs i = cnt τ0 xs i := by
    apply cnt_congr
    intro x hx
    exact litVal_congr (hagree _ (hvars x hx))
  have hreg : ∀ i j, 1 ≤ i → i ≤ xs.length → 1 ≤ j → j ≤ min i k →
      τ (triVar k base i j) = decide (j ≤ cnt τ xs i) := by
    intro i j hi hn hj hjk
    change extend valid lay val τ0 (lay (i, j)) = _
    rw [extend_lay hinj (show valid (i, j) from ⟨hi, hn, hj, hjk⟩), hcnt]
  refine ⟨τ, hagree, ?_⟩
  have hkn : k ≤ xs.length := hk.trans (cnt_le τ0 xs _)
  have hd := SeqDown.down_sound hreg
  intro c hc
  simp only [seqAtLeastDown, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hd c hc
  · rw [if_neg (by omega : ¬ xs.length < k)] at hc
    by_cases hk0 : k = 0
    · simp [hk0] at hc
    · simp only [hk0, if_false, List.mem_singleton] at hc
      subst c
      apply sat1
      rw [litVal_pl, hreg xs.length k (by omega) le_rfl (by omega) (by omega), hcnt]
      simp [hk]

/-- **Completeness** (down counter). -/
theorem seqAtLeastDown_complete {τ : ℕ → Bool} {xs : List ℕ} {k base : ℕ}
    (hsat : CnfSat τ (seqAtLeastDown xs k base)) : k ≤ cnt τ xs xs.length := by
  obtain ⟨hbuild, hlast⟩ := cnfSat_append.mp hsat
  have he := build_complete hbuild
  have bound : ∀ i, i ≤ xs.length → ∀ j,
      (triS k base i j).val τ = true → j ≤ cnt τ xs i := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      by_cases hz : j = 0
      · subst j
        exact Nat.zero_le _
      · simp [triS, hz, show 0 < j by omega] at hj
    | succ i ih =>
      intro hi j hj
      by_cases hz : j = 0
      · subst j
        exact Nat.zero_le _
      by_cases hbad : i + 1 < j ∨ k < j
      · simp [triS, hz, hbad] at hj
      have hjrow : j ≤ min (i + 1) k := by omega
      have hs : τ (triVar k base (i + 1) j) = true := by
        simpa [triS, hz, hbad] using hj
      have hclauses : ∀ c ∈
          [[ELit.lit (nl (triVar k base (i + 1) j)),
            triS k base i j, ELit.lit (at1 xs (i + 1))],
           [ELit.lit (nl (triVar k base (i + 1) j)),
            triS k base i j, triS k base i (j - 1)]], ESat τ c := by
        intro c hc
        apply he c
        unfold seqDownE
        apply List.mem_flatMap.mpr
        refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
        simpa [show j - 1 + 1 = j by omega] using hc
      have hfirst := hclauses
        [ELit.lit (nl (triVar k base (i + 1) j)),
          triS k base i j, ELit.lit (at1 xs (i + 1))] (by simp)
      have hsecond := hclauses
        [ELit.lit (nl (triVar k base (i + 1) j)),
          triS k base i j, triS k base i (j - 1)] (by simp)
      have hfirst' : (triS k base i j).val τ = true ∨
          litVal τ (at1 xs (i + 1)) = true := by
        simpa [ESat, hs] using hfirst
      have hsecond' : (triS k base i j).val τ = true ∨
          (triS k base i (j - 1)).val τ = true := by
        simpa [ESat, hs] using hsecond
      by_cases hp : (triS k base i j).val τ = true
      · exact (ih (by omega) j hp).trans (cnt_le_succ τ xs i)
      · have hx := hfirst'.resolve_left hp
        have hprev := ih (by omega) (j - 1) (hsecond'.resolve_left hp)
        rw [litVal_at1 (by omega) hi] at hx
        rw [cnt_succ, if_pos hx]
        omega
  by_cases hn : xs.length < k
  · have hempty := hlast [] (by simp [hn])
    simpa [ClauseSat] using hempty
  by_cases hk : k = 0
  · subst k
    exact Nat.zero_le _
  have hu : τ (triVar k base xs.length k) = true := by
    have hu := of_sat1 (hlast [pl (triVar k base xs.length k)] (by simp [hn, hk]))
    simpa using hu
  apply bound xs.length le_rfl k
  simp [triS, hk, hn, hu]

/-! ## 8. Reachability

Arcs `(x, y, g)` between nodes (natural numbers), present under `τ` when every guard literal in `g` is true.
`R u v` is the variable "`v` is reachable from `u` by a nonempty path". The clauses for a source `u` (the shape
of standard reachability encodings): for every arc `(x, y, g)`, `¬g ∨ R u y` if `x = u`, else
`¬R u x ∨ ¬g ∨ R u y`; then `¬R u u` (no cycle through `u`). -/

/-- The arcs present under `τ`. -/
def Active (τ : ℕ → Bool) (arcs : List (ℕ × ℕ × List ℕ)) (x y : ℕ) : Prop :=
  ∃ a ∈ arcs, a.1 = x ∧ a.2.1 = y ∧ ∀ g ∈ a.2.2, litVal τ g = true

/-- The reachability clauses for source `u`. -/
def reachClauses (arcs : List (ℕ × ℕ × List ℕ)) (R : ℕ → ℕ → ℕ) (u : ℕ) : List (List ℕ) :=
  arcs.map (fun a => (if a.1 = u then [] else [nl (R u a.1)]) ++ a.2.2.map compl ++ [pl (R u a.2.1)]) ++
    [[nl (R u u)]]

/-- **Extension theorem**: if no cycle of present arcs passes through `u`, the reachability variables can be set
(to "reachable from `u`") so that every clause holds; variables `0 … top` keep their values. Needs the
reachability variables above `top`, distinct for distinct targets, and the guards at most `top`. -/
theorem reachClauses_extend (arcs : List (ℕ × ℕ × List ℕ)) (R : ℕ → ℕ → ℕ) (u top : ℕ) (τ0 : ℕ → Bool)
    (hR : ∀ v, top < R u v) (hinj : ∀ v w, R u v = R u w → v = w)
    (hg : ∀ a ∈ arcs, ∀ g ∈ a.2.2, g / 2 ≤ top)
    (hacyc : ¬ Relation.TransGen (Active τ0 arcs) u u) :
    ∃ τ : ℕ → Bool, (∀ v ≤ top, τ v = τ0 v) ∧ CnfSat τ (reachClauses arcs R u) := by
  classical
  let τ : ℕ → Bool := extend (fun _ : ℕ => True) (R u)
    (fun v => decide (Relation.TransGen (Active τ0 arcs) u v)) τ0
  have hval : ∀ v, τ (R u v) = decide (Relation.TransGen (Active τ0 arcs) u v) := by
    intro v
    apply extend_lay (fun p q _ _ h => hinj p q h) trivial
  have hagree : ∀ v ≤ top, τ v = τ0 v := by
    intro v hv
    apply extend_other
    intro p _ hp
    have := hR p
    omega
  refine ⟨τ, hagree, ?_⟩
  unfold reachClauses
  apply cnfSat_append.mpr
  constructor
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    have hguard : ∀ g ∈ a.2.2, litVal τ g = litVal τ0 g := by
      intro g hmem
      exact litVal_congr (hagree _ (hg a ha g hmem))
    by_cases hall : ∀ g ∈ a.2.2, litVal τ0 g = true
    · have harc : Active τ0 arcs a.1 a.2.1 := ⟨a, ha, rfl, rfl, hall⟩
      by_cases hx : a.1 = u
      · have hpath : Relation.TransGen (Active τ0 arcs) u a.2.1 := by
          rw [hx] at harc
          exact Relation.TransGen.single harc
        refine ⟨pl (R u a.2.1), by simp, ?_⟩
        simp [hval, hpath]
      · by_cases hpath : Relation.TransGen (Active τ0 arcs) u a.1
        · have hy : Relation.TransGen (Active τ0 arcs) u a.2.1 :=
            Relation.TransGen.tail hpath harc
          refine ⟨pl (R u a.2.1), by simp, ?_⟩
          simp [hval, hy]
        · refine ⟨nl (R u a.1), by simp [hx], ?_⟩
          simp [hval, hpath]
    · push Not at hall
      obtain ⟨g, hmem, hfalse⟩ := hall
      refine ⟨compl g, ?_, ?_⟩
      · exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.2 ⟨g, hmem, rfl⟩))
      · rw [litVal_compl, hguard g hmem]
        cases hv : litVal τ0 g <;> simp_all
  · intro c hc
    have heq : c = [nl (R u u)] := by simpa using hc
    subst c
    apply sat1
    simp [hval, hacyc]

/-- One arc clause forces its target once the guards hold and the source is `u` or reached. -/
theorem reach_clause_forces {τ : ℕ → Bool} {a : ℕ × ℕ × List ℕ} {R : ℕ → ℕ → ℕ} {u : ℕ}
    (hc : ClauseSat τ ((if a.1 = u then [] else [nl (R u a.1)]) ++ a.2.2.map compl ++ [pl (R u a.2.1)]))
    (hg : ∀ g ∈ a.2.2, litVal τ g = true) (hx : a.1 = u ∨ τ (R u a.1) = true) : τ (R u a.2.1) = true := by
  obtain ⟨l, hl, hv⟩ := hc
  rw [List.mem_append, List.mem_append] at hl
  rcases hl with (h1 | h2) | h3
  · split_ifs at h1 with hxu
    · simp at h1
    · simp only [List.mem_singleton] at h1
      subst h1
      rw [litVal_nl] at hv
      rcases hx with hx | hx
      · exact absurd hx hxu
      · rw [hx] at hv; simp at hv
  · obtain ⟨g, hg', rfl⟩ := List.mem_map.1 h2
    rw [litVal_compl, hg g hg'] at hv
    simp at hv
  · simp only [List.mem_singleton] at h3
    subst h3
    rwa [litVal_pl] at hv

/-- **Completeness**: in any satisfying assignment no cycle of present arcs passes through `u`. -/
theorem reachClauses_complete (arcs : List (ℕ × ℕ × List ℕ)) (R : ℕ → ℕ → ℕ) (u : ℕ) (τ : ℕ → Bool)
    (hsat : CnfSat τ (reachClauses arcs R u)) : ¬ Relation.TransGen (Active τ arcs) u u := by
  have hforce : ∀ v, Relation.TransGen (Active τ arcs) u v → τ (R u v) = true := by
    intro v h
    induction h with
    | single hxy =>
      obtain ⟨a, ha, hx, hy, hg⟩ := hxy
      have := reach_clause_forces (hsat _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))) hg (Or.inl hx)
      rwa [hy] at this
    | tail _ hxy ih =>
      obtain ⟨a, ha, hx, hy, hg⟩ := hxy
      have := reach_clause_forces (hsat _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))) hg
        (Or.inr (by rw [hx]; exact ih))
      rwa [hy] at this
  intro h
  have h1 := hforce u h
  have hc := of_sat1 (hsat [nl (R u u)] (List.mem_append_right _ (List.mem_singleton_self _)))
  rw [litVal_nl, h1] at hc
  simp at hc


/-! ## 9. pysat's sequential counter (`CardEnc`, `EncType.seqcounter`)

The clause list of `CardEnc.atmost(lits, r, top_id = top, encoding = EncType.seqcounter)` in pysat 1.9 (checked on
832 cases): registers `R(d, j)` ("at least `j` of the first
`d + j` inputs") for diagonals `d = 0 … n - r - 1` and columns `j = 1 … r`, numbered `top + 2j - 1` (`d = 0`),
`top + 2j` (`d = 1`), `top + 2r + (d-2) r + j` (`d ≥ 2`); per `(d, j)` in that order: `¬x_{d+1} ∨ R(d,1)` (if
`j = 1`), `¬R(d,j) ∨ R(d+1,j)` (if `d < n-r-1`), `¬x_{d+j+1} ∨ ¬R(d,j) ∨ R(d,j+1)` (if `j < r`) else
`¬x_{d+r+1} ∨ ¬R(d,r)`. Special cases: `r = 0` (units `¬xᵢ`), `n ≤ r` (nothing), `r = n - 1` (one clause).
`atleast(lits, k)` is `atmost` of the negated literals with bound `n - k`. -/

def pysatVar (r top d j : ℕ) : ℕ :=
  if d = 0 then top + 2 * j - 1 else if d = 1 then top + 2 * j else top + 2 * r + (d - 2) * r + j

def pysatGen (xs : List ℕ) (r top : ℕ) : List (List ℕ) :=
  (List.range (xs.length - r)).flatMap fun d => (List.range r).flatMap fun j0 =>
    (if j0 = 0 then [[compl (at1 xs (d + 1)), pl (pysatVar r top d 1)]] else []) ++
    (if d + 1 < xs.length - r then [[nl (pysatVar r top d (j0 + 1)), pl (pysatVar r top (d + 1) (j0 + 1))]]
      else []) ++
    (if j0 + 1 < r then
      [[compl (at1 xs (d + j0 + 2)), nl (pysatVar r top d (j0 + 1)), pl (pysatVar r top d (j0 + 2))]]
     else [[compl (at1 xs (d + r + 1)), nl (pysatVar r top d r)]])

/-- pysat's `CardEnc.atmost` with `EncType.seqcounter`. -/
def pysatAtMost (xs : List ℕ) (r top : ℕ) : List (List ℕ) :=
  if r = 0 then xs.map (fun x => [compl x]) else if xs.length ≤ r then []
  else if r + 1 = xs.length then [xs.map compl] else pysatGen xs r top

/-- pysat's `CardEnc.atleast` with `EncType.seqcounter`. -/
def pysatAtLeast (xs : List ℕ) (k top : ℕ) : List (List ℕ) := pysatAtMost (xs.map compl) (xs.length - k) top

/-! Helper lemmas for `pysatAtMost_extend`. -/

namespace PysatExt

theorem var_gt {r top d j : ℕ} (hj : 1 ≤ j) : top < pysatVar r top d j := by
  unfold pysatVar
  split_ifs <;> omega

theorem var_inj {r top d j d' j' : ℕ}
    (hj : 1 ≤ j) (hjr : j ≤ r) (hj' : 1 ≤ j') (hjr' : j' ≤ r)
    (he : pysatVar r top d j = pysatVar r top d' j') : d = d' ∧ j = j' := by
  by_cases hd0 : d = 0 <;> by_cases hd1 : d = 1 <;>
    by_cases hd0' : d' = 0 <;> by_cases hd1' : d' = 1 <;>
    simp_all [pysatVar] <;> try omega
  have he' : (d - 2) * r + (j - 1) = (d' - 2) * r + (j' - 1) := by omega
  obtain ⟨h1, h2⟩ := rect_inj (by omega : j - 1 < r) (by omega : j' - 1 < r) he'
  exact ⟨by omega, by omega⟩

theorem gen_sound {τ : ℕ → Bool} {xs : List ℕ} {r top : ℕ}
    (hr : 1 ≤ r)
    (hreg : ∀ d j, d < xs.length - r → 1 ≤ j → j ≤ r →
      τ (pysatVar r top d j) = decide (j ≤ cnt τ xs (d + j)))
    (hle : cnt τ xs xs.length ≤ r) : CnfSat τ (pysatGen xs r top) := by
  intro c hc
  simp only [pysatGen, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨d, hd, j, hj, hc⟩ := hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · by_cases hz : j = 0
    · simp only [hz, if_true, List.mem_singleton] at hc
      subst c
      apply sat2
      rw [litVal_compl, litVal_at1 (by omega) (by omega), litVal_pl,
        hreg d 1 hd le_rfl hr]
      have hs := cnt_succ τ xs d
      cases hx : (inp xs (d + 1)).val τ <;> simp_all
    · simp [hz] at hc
  · by_cases hn : d + 1 < xs.length - r
    · simp only [hn, if_true, List.mem_singleton] at hc
      subst c
      apply sat2
      rw [litVal_nl, litVal_pl, hreg d (j + 1) hd (by omega) (by omega),
        hreg (d + 1) (j + 1) hn (by omega) (by omega)]
      have hm := cnt_mono τ xs (show d + (j + 1) ≤ d + 1 + (j + 1) by omega)
      by_cases hb : j + 1 ≤ cnt τ xs (d + (j + 1)) <;> simp [hb] <;> omega
    · simp [hn] at hc
  · by_cases hjr : j + 1 < r
    · simp only [hjr, if_true, List.mem_singleton] at hc
      subst c
      apply sat3
      rw [litVal_compl, litVal_at1 (by omega) (by omega), litVal_nl, litVal_pl,
        hreg d (j + 1) hd (by omega) (by omega),
        hreg d (j + 2) hd (by omega) (by omega)]
      have hs := cnt_succ τ xs (d + (j + 1))
      have he : d + (j + 1) + 1 = d + j + 2 := by omega
      have he' : d + (j + 2) = d + j + 2 := by omega
      rw [he] at hs
      rw [he']
      cases hx : (inp xs (d + j + 2)).val τ
      · simp
      · simp only [hx, if_true] at hs
        by_cases hb : j + 1 ≤ cnt τ xs (d + (j + 1)) <;> simp [hb] <;> omega
    · simp only [hjr, if_false, List.mem_singleton] at hc
      subst c
      apply sat2
      rw [litVal_compl, litVal_at1 (by omega) (by omega), litVal_nl,
        hreg d r hd hr le_rfl]
      have hs := cnt_succ τ xs (d + r)
      have hm := cnt_mono τ xs (show d + r + 1 ≤ xs.length by omega)
      cases hx : (inp xs (d + r + 1)).val τ
      · simp
      · simp only [hx, if_true] at hs
        right
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le]
        omega

end PysatExt

/-- **Extension theorem** (pysat atmost). -/
theorem pysatAtMost_extend {xs : List ℕ} {r top : ℕ} (τ0 : ℕ → Bool) (hvars : ∀ x ∈ xs, x / 2 ≤ top)
    (hle : cnt τ0 xs xs.length ≤ r) :
    ∃ τ : ℕ → Bool, (∀ v ≤ top, τ v = τ0 v) ∧ CnfSat τ (pysatAtMost xs r top) := by
  by_cases hr0 : r = 0
  · obtain ⟨τ, ha, hs⟩ := sinzAtMost_extend τ0 hvars hle
    exact ⟨τ, ha, by simpa [pysatAtMost, sinzAtMost, hr0] using hs⟩
  by_cases hn : xs.length ≤ r
  · refine ⟨τ0, fun _ _ => rfl, ?_⟩
    simp [pysatAtMost, hr0, hn, CnfSat]
  by_cases he : r + 1 = xs.length
  · refine ⟨τ0, fun _ _ => rfl, ?_⟩
    simp only [pysatAtMost, hr0, if_false, hn, he, if_true]
    intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    by_contra hbad
    have hf : ∀ x ∈ xs.map compl, litVal τ0 x = false := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      cases hv : litVal τ0 y
      · exact False.elim (hbad ⟨compl y, List.mem_map.mpr ⟨y, hy, rfl⟩, by simp [hv]⟩)
      · simp [hv]
    have hz := cnt_zero_of_false hf xs.length
    have hm := cnt_map_compl τ0 xs xs.length le_rfl
    omega
  let valid : ℕ × ℕ → Prop := fun p => p.1 < xs.length - r ∧ 1 ≤ p.2 ∧ p.2 ≤ r
  let lay : ℕ × ℕ → ℕ := fun p => pysatVar r top p.1 p.2
  let val : ℕ × ℕ → Bool := fun p => decide (p.2 ≤ cnt τ0 xs (p.1 + p.2))
  let τ := extend valid lay val τ0
  have hagree : ∀ v ≤ top, τ v = τ0 v := by
    intro v hv
    apply extend_other
    intro p hp heq
    have hg : top < lay p := PysatExt.var_gt hp.2.1
    omega
  have hinj : ∀ p q, valid p → valid q → lay p = lay q → p = q := by
    intro p q hp hq heq
    have hh := PysatExt.var_inj hp.2.1 hp.2.2 hq.2.1 hq.2.2 heq
    exact Prod.ext hh.1 hh.2
  have hcnt : ∀ i, cnt τ xs i = cnt τ0 xs i :=
    cnt_congr (fun x hx => litVal_congr (hagree _ (hvars x hx)))
  refine ⟨τ, hagree, ?_⟩
  simp only [pysatAtMost, hr0, if_false, hn, he]
  apply PysatExt.gen_sound (by omega)
  · intro d j hd hj hjr
    change extend valid lay val τ0 (lay (d, j)) = _
    rw [extend_lay hinj (show valid (d, j) from ⟨hd, hj, hjr⟩), hcnt]
  · rw [hcnt]
    exact hle

/-! Helper lemmas for `pysatAtMost_complete`. -/

namespace PysatCompl

theorem mem_a {xs : List ℕ} {r top d : ℕ} (hr : 1 ≤ r) (hd : d < xs.length - r) :
    [compl (at1 xs (d + 1)), pl (pysatVar r top d 1)] ∈ pysatGen xs r top := by
  unfold pysatGen
  apply List.mem_flatMap.mpr
  refine ⟨d, List.mem_range.mpr hd, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
  simp

theorem mem_b {xs : List ℕ} {r top d j : ℕ}
    (hd : d + 1 < xs.length - r) (hj : 1 ≤ j) (hjr : j ≤ r) :
    [nl (pysatVar r top d j), pl (pysatVar r top (d + 1) j)] ∈ pysatGen xs r top := by
  unfold pysatGen
  apply List.mem_flatMap.mpr
  refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
  simp [hd, show j - 1 + 1 = j by omega]

theorem mem_c {xs : List ℕ} {r top d j : ℕ}
    (hd : d < xs.length - r) (hj : 1 ≤ j) (hjr : j < r) :
    [compl (at1 xs (d + j + 1)), nl (pysatVar r top d j),
      pl (pysatVar r top d (j + 1))] ∈ pysatGen xs r top := by
  unfold pysatGen
  apply List.mem_flatMap.mpr
  refine ⟨d, List.mem_range.mpr hd, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
  simp [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega,
    show d + (j - 1) + 2 = d + j + 1 by omega, hjr]

theorem mem_o {xs : List ℕ} {r top d : ℕ} (hr : 1 ≤ r) (hd : d < xs.length - r) :
    [compl (at1 xs (d + r + 1)), nl (pysatVar r top d r)] ∈ pysatGen xs r top := by
  unfold pysatGen
  apply List.mem_flatMap.mpr
  refine ⟨d, List.mem_range.mpr hd, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩
  simp [show r - 1 + 1 = r by omega]

theorem forced {τ : ℕ → Bool} {xs : List ℕ} {r top : ℕ}
    (hr : 1 ≤ r) (hsat : CnfSat τ (pysatGen xs r top)) :
    ∀ i d j, d + j = i → d < xs.length - r → 1 ≤ j → j ≤ r →
      j ≤ cnt τ xs i → τ (pysatVar r top d j) = true := by
  intro i
  induction i with
  | zero =>
    intro d j he hd hj hjr hc
    omega
  | succ i ih =>
    intro d j he hd hj hjr hc
    have hstep := cnt_succ τ xs i
    have hin : i + 1 ≤ xs.length := by omega
    by_cases hp : j ≤ cnt τ xs i
    · have hdpos : 1 ≤ d := by
        have := cnt_le τ xs i
        omega
      have hs := ih (d - 1) j (by omega) (by omega) hj hjr hp
      have hb := of_sat2 (hsat _ (PysatCompl.mem_b
        (d := d - 1) (j := j) (by omega) hj hjr))
      rw [litVal_nl, litVal_pl, hs] at hb
      simpa [show d - 1 + 1 = d by omega] using hb
    · have hx : (inp xs (i + 1)).val τ = true := by
        by_contra hf
        simp only [hf, if_false, Nat.add_zero] at hstep
        omega
      have hx' : litVal τ (at1 xs (i + 1)) = true := by
        rw [litVal_at1 (by omega) hin]
        exact hx
      by_cases hjone : j = 1
      · subst j
        have ha := of_sat2 (hsat _ (PysatCompl.mem_a hr hd))
        have he' : d + 1 = i + 1 := by omega
        rw [litVal_compl, he', hx', litVal_pl] at ha
        simpa using ha
      · simp only [hx, if_true] at hstep
        have hs := ih d (j - 1) (by omega) hd (by omega) (by omega) (by omega)
        have hcc := of_sat3 (hsat _ (PysatCompl.mem_c
          (d := d) (j := j - 1) hd (by omega) (by omega)))
        rw [litVal_compl, litVal_nl, litVal_pl, hs,
          show d + (j - 1) + 1 = i + 1 by omega, hx'] at hcc
        simpa [show j - 1 + 1 = j by omega] using hcc

theorem gen_complete {τ : ℕ → Bool} {xs : List ℕ} {r top : ℕ}
    (hr : 1 ≤ r) (hsat : CnfSat τ (pysatGen xs r top)) : cnt τ xs xs.length ≤ r := by
  have key : ∀ i, i ≤ xs.length → cnt τ xs i ≤ r := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hle := ih (by omega)
      cases hx : (inp xs (i + 1)).val τ
      · rw [cnt_of_false hx]
        exact hle
      · rw [cnt_of_true hx]
        by_contra hgt
        have he : cnt τ xs i = r := by omega
        have hri : r ≤ i := by
          have := cnt_le τ xs i
          omega
        have hd : i - r < xs.length - r := by omega
        have hs := PysatCompl.forced hr hsat i (i - r) r
          (by omega) hd hr le_rfl (by omega)
        have ho := of_sat2 (hsat _ (PysatCompl.mem_o hr hd))
        rw [litVal_compl, litVal_nl, hs, show i - r + r + 1 = i + 1 by omega,
          litVal_at1 (by omega) hi, hx] at ho
        simp at ho
  exact key _ le_rfl

end PysatCompl

/-- **Completeness** (pysat atmost). -/
theorem pysatAtMost_complete {τ : ℕ → Bool} {xs : List ℕ} {r top : ℕ}
    (hsat : CnfSat τ (pysatAtMost xs r top)) : cnt τ xs xs.length ≤ r := by
  unfold pysatAtMost at hsat
  split_ifs at hsat with hr hn he
  · subst r
    have hf : ∀ x ∈ xs, litVal τ x = false := by
      intro x hx
      have hu := of_sat1 (hsat [compl x] (List.mem_map.mpr ⟨x, hx, rfl⟩))
      simpa using hu
    rw [cnt_zero_of_false hf]
  · exact (cnt_le τ xs _).trans hn
  · obtain ⟨l, hl, hv⟩ := hsat (xs.map compl) (by simp)
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hl
    have hx : (inp (xs.map compl) (idx + 1)).val τ = true := by
      unfold inp
      rw [if_pos ⟨by omega, by omega⟩]
      simp only [ELit.val_lit, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ hidx, hval]
      exact hv
    have hpos : 1 ≤ cnt τ (xs.map compl) (idx + 1) := by
      rw [cnt_of_true hx]
      omega
    have hidx' : idx + 1 ≤ xs.length := by simpa using hidx
    have hm := cnt_mono τ (xs.map compl) hidx'
    have hc := cnt_map_compl τ xs xs.length le_rfl
    omega
  · exact PysatCompl.gen_complete (by omega) hsat
/-- **Extension theorem** (pysat atleast): if at least `k` of `xs` are true under `τ0`, some `τ` agreeing on
`0 … top` satisfies `pysatAtLeast xs k top`. -/
theorem pysatAtLeast_extend {xs : List ℕ} {k top : ℕ} (τ0 : ℕ → Bool) (hvars : ∀ x ∈ xs, x / 2 ≤ top)
    (hk : k ≤ cnt τ0 xs xs.length) :
    ∃ τ : ℕ → Bool, (∀ v ≤ top, τ v = τ0 v) ∧ CnfSat τ (pysatAtLeast xs k top) := by
  unfold pysatAtLeast
  apply pysatAtMost_extend
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := hvars x hx
    unfold compl
    split_ifs <;> omega
  · have := cnt_map_compl τ0 xs xs.length le_rfl
    rw [List.length_map]
    omega

/-- **Completeness** (pysat atleast; pysat rejects `k > n`). -/
theorem pysatAtLeast_complete {τ : ℕ → Bool} {xs : List ℕ} {k top : ℕ} (hk : k ≤ xs.length)
    (hsat : CnfSat τ (pysatAtLeast xs k top)) : k ≤ cnt τ xs xs.length := by
  have h1 := pysatAtMost_complete hsat
  rw [List.length_map] at h1
  have := cnt_map_compl τ xs xs.length le_rfl
  omega


/-! ## 10. Totalizer (Bailleux–Boufkhad), nodes numbered as a heap

Node `t` covers input positions `[lo, hi)` (root `1` over `[0, n)`, children `2t` over `[lo, mid)` and `2t + 1`
over `[mid, hi)`, `mid = lo + (hi - lo) / 2`). Output `s` of a node ("at least `s` of its inputs") is TRUE for
`s = 0`, FALSE above the node's size, the input literal at a leaf, and the variable `base + (t - 1) C + s` at an
inner node (`1 ≤ s ≤ min (hi - lo) C`, `C` the cap). Clauses of an inner node: `out_a(α) ∧ out_b(β) → out_t(α + β)`
(`1 ≤ α + β ≤ C`) and `out_t(α + β + 1) → out_a(α + 1) ∨ out_b(β + 1)` (`α + β + 1 ≤ min (hi - lo) C`). -/

def totOut (xs : List ℕ) (C base t lo hi s : ℕ) : ELit :=
  if s = 0 then ELit.tt else if hi - lo < s then ELit.ff
  else if hi - lo = 1 then ELit.lit (xs.getD lo 0) else ELit.lit (pl (base + (t - 1) * C + s))

def totNode (xs : List ℕ) (C base t lo mid hi : ℕ) : List (List ELit) :=
  ((List.range (min (mid - lo) C + 1)).flatMap fun α => (List.range (min (hi - mid) C + 1)).flatMap fun β =>
    if 1 ≤ α + β ∧ α + β ≤ C then
      [[(totOut xs C base (2 * t) lo mid α).neg, (totOut xs C base (2 * t + 1) mid hi β).neg,
        totOut xs C base t lo hi (α + β)]]
    else []) ++
  ((List.range (min (mid - lo) C + 1)).flatMap fun α => (List.range (min (hi - mid) C + 1)).flatMap fun β =>
    if α + β + 1 ≤ min (hi - lo) C then
      [[(totOut xs C base t lo hi (α + β + 1)).neg, totOut xs C base (2 * t) lo mid (α + 1),
        totOut xs C base (2 * t + 1) mid hi (β + 1)]]
    else [])

/-- The clauses of the subtree at node `t` over `[lo, hi)` (fuel `f`). -/
def totE (xs : List ℕ) (C base : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List ELit)
  | 0, _, _, _ => []
  | f + 1, t, lo, hi =>
    if hi - lo ≤ 1 then [] else
      totNode xs C base t lo (lo + (hi - lo) / 2) hi ++ totE xs C base f (2 * t) lo (lo + (hi - lo) / 2) ++
        totE xs C base f (2 * t + 1) (lo + (hi - lo) / 2) hi

/-- Totalizer "at most `k` of `xs`" (outputs capped at `k + 1`, then `¬out(k + 1)` at the root). -/
def totAtMost (xs : List ℕ) (k base : ℕ) : List (List ℕ) :=
  build (totE xs (k + 1) base xs.length 1 0 xs.length ++
    [[(totOut xs (k + 1) base 1 0 xs.length (k + 1)).neg]])

/-- Totalizer "at least `k` of `xs`" (outputs capped at `k`, then `out(k)` at the root). -/
def totAtLeast (xs : List ℕ) (k base : ℕ) : List (List ℕ) :=
  build (totE xs k base xs.length 1 0 xs.length ++ [[totOut xs k base 1 0 xs.length k]])

/-! Helper lemmas for `totAtMost_extend`. -/

namespace TotMaxExt

def rng (n t : ℕ) : ℕ × ℕ :=
  if t ≤ 1 then (0, n) else
    let p := rng n (t / 2)
    let m := p.1 + (p.2 - p.1) / 2
    if t % 2 = 0 then (p.1, m) else (m, p.2)
termination_by t

theorem rng_root (n : ℕ) : rng n 1 = (0, n) := by
  rw [rng]
  simp

theorem rng_left {n t lo hi : ℕ} (ht : 1 ≤ t) (hr : rng n t = (lo, hi)) :
    rng n (2 * t) = (lo, lo + (hi - lo) / 2) := by
  rw [rng]
  rw [if_neg (by omega), show 2 * t / 2 = t by omega, hr]
  simp

theorem rng_right {n t lo hi : ℕ} (ht : 1 ≤ t) (hr : rng n t = (lo, hi)) :
    rng n (2 * t + 1) = (lo + (hi - lo) / 2, hi) := by
  rw [rng]
  rw [if_neg (by omega), show (2 * t + 1) / 2 = t by omega, hr]
  simp

theorem count_bound (τ : ℕ → Bool) (xs : List ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    cnt τ xs hi - cnt τ xs lo ≤ hi - lo := by
  induction h with
  | refl => simp
  | @step hi h ih =>
    have hc := cnt_succ_le τ xs hi
    have hm := cnt_mono τ xs h
    have hle : lo ≤ hi := h
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem out_val {τ : ℕ → Bool} {xs : List ℕ} {C base : ℕ}
    (hreg : ∀ t s, 1 ≤ t → 1 ≤ s → s ≤ C →
      τ (base + (t - 1) * C + s) =
        decide (s ≤ cnt τ xs (rng xs.length t).2 - cnt τ xs (rng xs.length t).1))
    {t lo hi s : ℕ} (ht : 1 ≤ t) (hl : lo ≤ hi) (hh : hi ≤ xs.length)
    (hr : rng xs.length t = (lo, hi)) (hs : s ≤ C) :
    (totOut xs C base t lo hi s).val τ = decide (s ≤ cnt τ xs hi - cnt τ xs lo) := by
  by_cases hz : s = 0
  · simp [totOut, hz]
  by_cases hb : hi - lo < s
  · have hn : ¬ s ≤ cnt τ xs hi - cnt τ xs lo := by
      have := count_bound τ xs hl
      omega
    simp [totOut, hz, hb, hn]
  by_cases he : hi - lo = 1
  · have hhi : hi = lo + 1 := by omega
    have hsi : s = 1 := by omega
    have hv : (inp xs (lo + 1)).val τ = litVal τ (xs.getD lo 0) := by
      simp [inp, show lo + 1 ≤ xs.length by omega]
    have hc := cnt_succ τ xs lo
    rw [hv] at hc
    unfold totOut
    rw [if_neg hz, if_neg hb, if_pos he]
    change litVal τ (xs.getD lo 0) = _
    rw [hhi, hsi, hc]
    cases hv' : litVal τ (xs.getD lo 0) <;> simp
  · have hv := hreg t s ht (by omega) hs
    simpa [totOut, hz, hb, he, hr] using hv

theorem node_sound {τ : ℕ → Bool} {xs : List ℕ} {C base t lo mid hi : ℕ}
    (hl : lo ≤ mid) (hh : mid ≤ hi)
    (hleft : ∀ s, s ≤ C → (totOut xs C base (2 * t) lo mid s).val τ =
      decide (s ≤ cnt τ xs mid - cnt τ xs lo))
    (hright : ∀ s, s ≤ C → (totOut xs C base (2 * t + 1) mid hi s).val τ =
      decide (s ≤ cnt τ xs hi - cnt τ xs mid))
    (hcur : ∀ s, s ≤ C → (totOut xs C base t lo hi s).val τ =
      decide (s ≤ cnt τ xs hi - cnt τ xs lo)) :
    ∀ c ∈ totNode xs C base t lo mid hi, ESat τ c := by
  have hm := cnt_mono τ xs hl
  have hn := cnt_mono τ xs hh
  intro c hc
  simp only [totNode, List.mem_append] at hc
  rcases hc with hc | hc
  · simp only [List.mem_flatMap, List.mem_range] at hc
    obtain ⟨a, ha, b, hb, hc⟩ := hc
    split_ifs at hc with hab
    · simp only [List.mem_singleton] at hc
      subst c
      have haC : a ≤ C := by omega
      have hbC : b ≤ C := by omega
      have habC : a + b ≤ C := hab.2
      simp [ESat, hleft a haC, hright b hbC, hcur (a + b) habC]
      omega
    · simp at hc
  · simp only [List.mem_flatMap, List.mem_range] at hc
    obtain ⟨a, ha, b, hb, hc⟩ := hc
    split_ifs at hc with hab
    · simp only [List.mem_singleton] at hc
      subst c
      have haC : a + 1 ≤ C := by omega
      have hbC : b + 1 ≤ C := by omega
      have habC : a + b + 1 ≤ C := by omega
      simp [ESat, hleft (a + 1) haC, hright (b + 1) hbC, hcur (a + b + 1) habC]
      omega
    · simp at hc

theorem tree_sound {τ : ℕ → Bool} {xs : List ℕ} {C base : ℕ}
    (hreg : ∀ t s, 1 ≤ t → 1 ≤ s → s ≤ C →
      τ (base + (t - 1) * C + s) =
        decide (s ≤ cnt τ xs (rng xs.length t).2 - cnt τ xs (rng xs.length t).1))
    (f : ℕ) : ∀ t lo hi, 1 ≤ t → lo ≤ hi → hi ≤ xs.length →
      rng xs.length t = (lo, hi) → ∀ c ∈ totE xs C base f t lo hi, ESat τ c := by
  induction f with
  | zero => simp [totE]
  | succ f ih =>
    intro t lo hi ht hl hh hr c hc
    rw [totE] at hc
    split_ifs at hc with hsmall
    · simp at hc
    · let mid := lo + (hi - lo) / 2
      have hdiv := Nat.div_le_self (hi - lo) 2
      have hlm : lo ≤ mid := by dsimp [mid]; omega
      have hmh : mid ≤ hi := by dsimp [mid]; omega
      have hrl : rng xs.length (2 * t) = (lo, mid) := rng_left ht hr
      have hrr : rng xs.length (2 * t + 1) = (mid, hi) := rng_right ht hr
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · apply node_sound hlm hmh
          (fun s hs => out_val hreg (by omega) hlm (by omega) hrl hs)
          (fun s hs => out_val hreg (by omega) hmh hh hrr hs)
          (fun s hs => out_val hreg ht hl hh hr hs) c hc
      · exact ih (2 * t) lo mid (by omega) hlm (by omega) hrl c hc
      · exact ih (2 * t + 1) mid hi (by omega) hmh hh hrr c hc

end TotMaxExt

/-- **Extension theorem** (totalizer, at most). -/
theorem totAtMost_extend {xs : List ℕ} {k base : ℕ} (τ0 : ℕ → Bool) (hvars : ∀ x ∈ xs, x / 2 ≤ base)
    (hle : cnt τ0 xs xs.length ≤ k) :
    ∃ τ : ℕ → Bool, (∀ v ≤ base, τ v = τ0 v) ∧ CnfSat τ (totAtMost xs k base) := by
  let C := k + 1
  let valid : ℕ × ℕ → Prop := fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ C
  let lay : ℕ × ℕ → ℕ := fun p => base + (p.1 - 1) * C + p.2
  let val : ℕ × ℕ → Bool := fun p =>
    decide (p.2 ≤ cnt τ0 xs (TotMaxExt.rng xs.length p.1).2 -
      cnt τ0 xs (TotMaxExt.rng xs.length p.1).1)
  let τ := extend valid lay val τ0
  have hagree : ∀ v ≤ base, τ v = τ0 v := by
    intro v hv
    apply extend_other
    intro p hp he
    dsimp [valid, lay] at hp he
    omega
  have hinj : ∀ p q, valid p → valid q → lay p = lay q → p = q := by
    intro p q hp hq he
    dsimp [valid, lay] at hp hq he
    have he' : (p.1 - 1) * C + (p.2 - 1) = (q.1 - 1) * C + (q.2 - 1) := by omega
    have hh := rect_inj (by omega : p.2 - 1 < C) (by omega : q.2 - 1 < C) he'
    apply Prod.ext <;> omega
  have hcnt : ∀ i, cnt τ xs i = cnt τ0 xs i := by
    apply cnt_congr
    intro x hx
    exact litVal_congr (hagree _ (hvars x hx))
  have hreg : ∀ t s, 1 ≤ t → 1 ≤ s → s ≤ C →
      τ (base + (t - 1) * C + s) =
        decide (s ≤ cnt τ xs (TotMaxExt.rng xs.length t).2 -
          cnt τ xs (TotMaxExt.rng xs.length t).1) := by
    intro t s ht hs hC
    change extend valid lay val τ0 (lay (t, s)) = _
    rw [extend_lay hinj (show valid (t, s) from ⟨ht, hs, hC⟩)]
    simp only [val, hcnt]
  refine ⟨τ, hagree, ?_⟩
  apply build_sound
  intro c hc
  change c ∈ totE xs C base xs.length 1 0 xs.length ++
    [[(totOut xs C base 1 0 xs.length C).neg]] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact TotMaxExt.tree_sound hreg xs.length 1 0 xs.length (by omega)
      (by omega) le_rfl (TotMaxExt.rng_root xs.length) c hc
  · simp only [List.mem_singleton] at hc
    subst c
    have hv := TotMaxExt.out_val hreg (t := 1) (lo := 0) (hi := xs.length)
      (s := C) (by omega) (by omega) le_rfl (TotMaxExt.rng_root xs.length) le_rfl
    have hn : ¬ C ≤ cnt τ xs xs.length - cnt τ xs 0 := by
      rw [hcnt, hcnt]
      simp only [cnt]
      dsimp [C]
      omega
    simp [ESat, hv, hn]

/-! Helper lemmas for `totAtMost_complete`. -/

namespace TotMaxCompl

theorem count_range (τ : ℕ → Bool) (xs : List ℕ) {lo hi : ℕ}
    (hle : lo ≤ hi) : cnt τ xs hi - cnt τ xs lo ≤ hi - lo := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have h : cnt τ xs (lo + d) ≤ cnt τ xs lo + d := by
    induction d with
    | zero => simp
    | succ d ih =>
      simpa only [Nat.add_assoc] using
        (cnt_succ_le τ xs (lo + d)).trans (Nat.add_le_add_right (ih (by omega)) 1)
  omega

theorem force {τ : ℕ → Bool} {xs : List ℕ} {C base : ℕ} (f : ℕ) :
    ∀ t lo hi, lo ≤ hi → hi ≤ xs.length → hi - lo ≤ f →
      (∀ c ∈ totE xs C base f t lo hi, ESat τ c) →
      ∀ s, s ≤ C → s ≤ cnt τ xs hi - cnt τ xs lo →
        (totOut xs C base t lo hi s).val τ = true := by
  induction f with
  | zero =>
    intro t lo hi hlo hhi hf hs s hC hc
    have he : hi = lo := by omega
    have hz : s = 0 := by simp [he] at hc; omega
    simp [totOut, hz]
  | succ f ih =>
    intro t lo hi hlo hhi hf hs s hC hc
    by_cases hz : s = 0
    · simp [totOut, hz]
    have hsize := TotMaxCompl.count_range τ xs hlo
    by_cases hsmall : hi - lo ≤ 1
    · have he : hi = lo + 1 := by omega
      have hsone : s = 1 := by omega
      have hv : (inp xs (lo + 1)).val τ = true := by
        have hstep := cnt_succ τ xs lo
        rw [he] at hc
        split_ifs at hstep with hx
        · exact hx
        · omega
      have hv' : litVal τ (xs.getD lo 0) = true := by
        simpa [inp, show lo + 1 ≤ xs.length by omega] using hv
      simpa [totOut, hsone, show hi - lo = 1 by omega] using hv'
    let mid := lo + (hi - lo) / 2
    have hlm : lo ≤ mid := by dsimp [mid]; omega
    have hmh : mid ≤ hi := by dsimp [mid]; omega
    have hfl : mid - lo ≤ f := by dsimp [mid]; omega
    have hfr : hi - mid ≤ f := by dsimp [mid]; omega
    have hall : ∀ c ∈ totNode xs C base t lo mid hi ++
        totE xs C base f (2 * t) lo mid ++
        totE xs C base f (2 * t + 1) mid hi, ESat τ c := by
      simpa only [totE, if_neg hsmall] using hs
    have hleft : ∀ c ∈ totE xs C base f (2 * t) lo mid, ESat τ c := by
      intro c hm
      exact hall c (List.mem_append_left _ (List.mem_append_right _ hm))
    have hright : ∀ c ∈ totE xs C base f (2 * t + 1) mid hi, ESat τ c := by
      intro c hm
      exact hall c (List.mem_append_right _ hm)
    have hml := cnt_mono τ xs hlm
    have hmr := cnt_mono τ xs hmh
    have hcl := TotMaxCompl.count_range τ xs hlm
    have hcr := TotMaxCompl.count_range τ xs hmh
    let a := min s (cnt τ xs mid - cnt τ xs lo)
    let b := s - a
    have ha : a ≤ cnt τ xs mid - cnt τ xs lo := by dsimp [a]; omega
    have hb : b ≤ cnt τ xs hi - cnt τ xs mid := by dsimp [a, b]; omega
    have has : a ≤ s := by dsimp [a]; omega
    have hbs : b ≤ s := by dsimp [b]; omega
    have hab : a + b = s := by dsimp [b]; omega
    have hla := ih (2 * t) lo mid hlm (by omega) hfl hleft a (by omega) ha
    have hrb := ih (2 * t + 1) mid hi hmh hhi hfr hright b (by omega) hb
    have hclause : ESat τ
        [(totOut xs C base (2 * t) lo mid a).neg,
         (totOut xs C base (2 * t + 1) mid hi b).neg,
         totOut xs C base t lo hi (a + b)] := by
      apply hall
      apply List.mem_append_left
      apply List.mem_append_left
      unfold totNode
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
      rw [if_pos (show 1 ≤ a + b ∧ a + b ≤ C by omega)]
      simp
    simpa [ESat, hla, hrb, hab] using hclause

end TotMaxCompl

/-- **Completeness** (totalizer, at most). -/
theorem totAtMost_complete {τ : ℕ → Bool} {xs : List ℕ} {k base : ℕ}
    (hsat : CnfSat τ (totAtMost xs k base)) : cnt τ xs xs.length ≤ k := by
  have he := build_complete hsat
  have htree : ∀ c ∈ totE xs (k + 1) base xs.length 1 0 xs.length, ESat τ c := by
    intro c hc
    exact he c (List.mem_append_left _ hc)
  have hroot := he [(totOut xs (k + 1) base 1 0 xs.length (k + 1)).neg]
    (List.mem_append_right _ (by simp))
  by_contra hn
  have hv := TotMaxCompl.force xs.length 1 0 xs.length (by omega) le_rfl
    (by omega) htree (k + 1) le_rfl (by simp [cnt]; omega)
  simpa [ESat, hv] using hroot

/-! Helper lemmas for `totAtLeast_extend`. -/

namespace TotMinExt

def rng (n t : ℕ) : ℕ × ℕ :=
  if t ≤ 1 then (0, n) else
    let p := rng n (t / 2)
    let mid := p.1 + (p.2 - p.1) / 2
    if t % 2 = 0 then (p.1, mid) else (mid, p.2)
termination_by t

theorem rng_root (n : ℕ) : rng n 1 = (0, n) := by
  rw [rng]
  simp

theorem rng_left (n t : ℕ) (ht : 1 ≤ t) :
    rng n (2 * t) = ((rng n t).1, (rng n t).1 + ((rng n t).2 - (rng n t).1) / 2) := by
  rw [rng]
  simp only [show ¬ 2 * t ≤ 1 by omega, if_false,
    show 2 * t / 2 = t by omega, show 2 * t % 2 = 0 by omega, if_true]

theorem rng_right (n t : ℕ) (ht : 1 ≤ t) :
    rng n (2 * t + 1) = ((rng n t).1 + ((rng n t).2 - (rng n t).1) / 2, (rng n t).2) := by
  rw [rng]
  simp only [show ¬ 2 * t + 1 ≤ 1 by omega, if_false,
    show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega,
    show ¬ (1 : ℕ) = 0 by omega, if_false]

theorem cnt_gap (τ : ℕ → Bool) (xs : List ℕ) (lo hi : ℕ) (h : lo ≤ hi) :
    cnt τ xs hi - cnt τ xs lo ≤ hi - lo := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hh : ∀ d, cnt τ xs (lo + d) ≤ cnt τ xs lo + d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hs := cnt_succ_le τ xs (lo + d)
      have he : lo + (d + 1) = lo + d + 1 := by omega
      rw [he]
      omega
  have := hh d
  omega

def Canon (τ : ℕ → Bool) (xs : List ℕ) (C base : ℕ) : Prop :=
  ∀ t s, 1 ≤ t → 1 ≤ s → s ≤ C →
    τ (base + (t - 1) * C + s) =
      decide (s ≤ cnt τ xs (rng xs.length t).2 - cnt τ xs (rng xs.length t).1)

theorem out_val {τ : ℕ → Bool} {xs : List ℕ} {C base t lo hi s : ℕ}
    (hR : Canon τ xs C base) (ht : 1 ≤ t) (hl : lo ≤ hi) (hh : hi ≤ xs.length)
    (hr : rng xs.length t = (lo, hi)) (hs : s ≤ C) :
    (totOut xs C base t lo hi s).val τ = decide (s ≤ cnt τ xs hi - cnt τ xs lo) := by
  unfold totOut
  split_ifs with hz hb he
  · simp [hz]
  · have hgap := cnt_gap τ xs lo hi hl
    simp only [ELit.val_ff, Bool.false_eq, decide_eq_false_iff_not]
    omega
  · have hhi : hi = lo + 1 := by omega
    have hsi : s = 1 := by omega
    subst hi
    subst s
    have hv : (inp xs (lo + 1)).val τ = litVal τ (xs.getD lo 0) := by
      simp [inp, show lo + 1 ≤ xs.length from hh]
    have hc := cnt_succ τ xs lo
    rw [hv] at hc
    simp only [ELit.val_lit]
    cases hval : litVal τ (xs.getD lo 0) <;> simp_all
  · simp only [ELit.val_lit, litVal_pl]
    rw [hR t s ht (by omega) hs, hr]

theorem canon_exists {xs : List ℕ} {C base : ℕ} (τ0 : ℕ → Bool)
    (hvars : ∀ x ∈ xs, x / 2 ≤ base) :
    ∃ τ : ℕ → Bool, (∀ v ≤ base, τ v = τ0 v) ∧ Canon τ xs C base := by
  classical
  let valid : ℕ × ℕ → Prop := fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ C
  let lay : ℕ × ℕ → ℕ := fun p => base + (p.1 - 1) * C + p.2
  let val : ℕ × ℕ → Bool := fun p =>
    decide (p.2 ≤ cnt τ0 xs (rng xs.length p.1).2 - cnt τ0 xs (rng xs.length p.1).1)
  let τ := extend valid lay val τ0
  have hinj : ∀ p q, valid p → valid q → lay p = lay q → p = q := by
    rintro ⟨t, s⟩ ⟨u, r⟩ hp hq he
    dsimp [valid, lay] at hp hq he
    have hin := rect_inj (K := C) (a := t - 1) (b := s - 1)
      (a' := u - 1) (b' := r - 1) (by omega) (by omega) (by omega)
    have ht : t = u := by omega
    have hs : s = r := by omega
    simp [ht, hs]
  have hold : ∀ v ≤ base, τ v = τ0 v := by
    intro v hv
    apply extend_other
    intro p hp
    dsimp [valid, lay] at hp ⊢
    omega
  have hc : ∀ i, cnt τ xs i = cnt τ0 xs i := by
    apply cnt_congr
    intro x hx
    exact litVal_congr (hold _ (hvars x hx))
  refine ⟨τ, hold, ?_⟩
  intro t s ht hs hC
  have hv := extend_lay (val := val) (τ0 := τ0) hinj (p := (t, s)) ⟨ht, hs, hC⟩
  change τ (base + (t - 1) * C + s) = _ at hv
  rw [hv]
  dsimp [val]
  rw [hc, hc]

theorem esat_three {τ : ℕ → Bool} {a b c : ELit}
    (h : a.val τ = true ∨ b.val τ = true ∨ c.val τ = true) : ESat τ [a, b, c] := by
  rcases h with h | h | h
  · exact ⟨a, by simp, h⟩
  · exact ⟨b, by simp, h⟩
  · exact ⟨c, by simp, h⟩

theorem node_sound {τ : ℕ → Bool} {xs : List ℕ} {C base t lo hi : ℕ}
    (hR : Canon τ xs C base) (ht : 1 ≤ t) (hl : lo ≤ hi) (hh : hi ≤ xs.length)
    (hr : rng xs.length t = (lo, hi)) :
    ∀ c ∈ totNode xs C base t lo (lo + (hi - lo) / 2) hi, ESat τ c := by
  let mid := lo + (hi - lo) / 2
  have hlm : lo ≤ mid := by dsimp [mid]; omega
  have hmh : mid ≤ hi := by dsimp [mid]; omega
  have hra : rng xs.length (2 * t) = (lo, mid) := by
    rw [rng_left _ _ ht, hr]
  have hrb : rng xs.length (2 * t + 1) = (mid, hi) := by
    rw [rng_right _ _ ht, hr]
  have vp : ∀ s, s ≤ C → (totOut xs C base t lo hi s).val τ =
      decide (s ≤ cnt τ xs hi - cnt τ xs lo) :=
    fun s hs => out_val hR ht hl hh hr hs
  have va : ∀ s, s ≤ C → (totOut xs C base (2 * t) lo mid s).val τ =
      decide (s ≤ cnt τ xs mid - cnt τ xs lo) :=
    fun s hs => out_val hR (by omega) hlm (by omega) hra hs
  have vb : ∀ s, s ≤ C → (totOut xs C base (2 * t + 1) mid hi s).val τ =
      decide (s ≤ cnt τ xs hi - cnt τ xs mid) :=
    fun s hs => out_val hR (by omega) hmh hh hrb hs
  have hca := cnt_mono τ xs hlm
  have hcb := cnt_mono τ xs hmh
  intro c hc
  change c ∈ totNode xs C base t lo mid hi at hc
  simp only [totNode, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨a, ha, b, hb, hc⟩ | ⟨a, ha, b, hb, hc⟩
  · split_ifs at hc with hab
    · simp only [List.mem_singleton] at hc
      subst c
      apply esat_three
      rw [ELit.val_neg, ELit.val_neg, va a (by omega), vb b (by omega), vp (a + b) hab.2]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    · simp at hc
  · split_ifs at hc with hab
    · simp only [List.mem_singleton] at hc
      subst c
      apply esat_three
      rw [ELit.val_neg, vp (a + b + 1) (by omega), va (a + 1) (by omega), vb (b + 1) (by omega)]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    · simp at hc

theorem tree_sound {τ : ℕ → Bool} {xs : List ℕ} {C base : ℕ}
    (hR : Canon τ xs C base) (f t lo hi : ℕ)
    (ht : 1 ≤ t) (hl : lo ≤ hi) (hh : hi ≤ xs.length)
    (hr : rng xs.length t = (lo, hi)) :
    ∀ c ∈ totE xs C base f t lo hi, ESat τ c := by
  induction f generalizing t lo hi with
  | zero => simp [totE]
  | succ f ih =>
    by_cases hsmall : hi - lo ≤ 1
    · simp [totE, hsmall]
    · have hlm : lo ≤ lo + (hi - lo) / 2 := by omega
      have hmh : lo + (hi - lo) / 2 ≤ hi := by omega
      have hra : rng xs.length (2 * t) = (lo, lo + (hi - lo) / 2) := by
        rw [rng_left _ _ ht, hr]
      have hrb : rng xs.length (2 * t + 1) = (lo + (hi - lo) / 2, hi) := by
        rw [rng_right _ _ ht, hr]
      intro c hc
      simp only [totE, if_neg hsmall, List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact node_sound hR ht hl hh hr c hc
      · exact ih _ _ _ (by omega) hlm (by omega) hra c hc
      · exact ih _ _ _ (by omega) hmh hh hrb c hc

end TotMinExt

/-- **Extension theorem** (totalizer, at least). -/
theorem totAtLeast_extend {xs : List ℕ} {k base : ℕ} (τ0 : ℕ → Bool) (hvars : ∀ x ∈ xs, x / 2 ≤ base)
    (hk : k ≤ cnt τ0 xs xs.length) :
    ∃ τ : ℕ → Bool, (∀ v ≤ base, τ v = τ0 v) ∧ CnfSat τ (totAtLeast xs k base) := by
  obtain ⟨τ, hold, hR⟩ := TotMinExt.canon_exists (C := k) τ0 hvars
  refine ⟨τ, hold, ?_⟩
  have hc : ∀ i, cnt τ xs i = cnt τ0 xs i := by
    apply cnt_congr
    intro x hx
    exact litVal_congr (hold _ (hvars x hx))
  apply build_sound
  intro c hmem
  rcases List.mem_append.1 hmem with hmem | hmem
  · exact TotMinExt.tree_sound hR xs.length 1 0 xs.length (by omega) (by omega)
      le_rfl (TotMinExt.rng_root _) c hmem
  · simp only [List.mem_singleton] at hmem
    subst c
    refine ⟨totOut xs k base 1 0 xs.length k, by simp, ?_⟩
    rw [TotMinExt.out_val hR (by omega) (by omega) le_rfl (TotMinExt.rng_root _) le_rfl]
    simp only [hc, cnt, Nat.sub_zero, decide_eq_true_eq]
    exact hk

/-! Helper lemmas for `totAtLeast_complete`. -/

namespace TotMinCompl

theorem count_gap (τ : ℕ → Bool) (xs : List ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    cnt τ xs hi - cnt τ xs lo ≤ hi - lo := by
  induction hi generalizing lo with
  | zero =>
    have : lo = 0 := by omega
    subst lo
    simp
  | succ hi ih =>
    by_cases hl : lo ≤ hi
    · have hb := ih hl
      have hm := cnt_mono τ xs hl
      have hn := cnt_succ_le τ xs hi
      omega
    · have : lo = hi + 1 := by omega
      subst lo
      simp

theorem output_size {τ : ℕ → Bool} {xs : List ℕ} {C base t lo hi s : ℕ}
    (hv : (totOut xs C base t lo hi s).val τ = true) : s ≤ hi - lo := by
  by_contra h
  have hs : s ≠ 0 := by omega
  have ht : hi - lo < s := by omega
  simp [totOut, hs, ht] at hv

theorem output_count {τ : ℕ → Bool} {xs : List ℕ} {C base f t lo hi s : ℕ}
    (hl : lo ≤ hi) (hh : hi ≤ xs.length) (hf : hi - lo ≤ f) (hc : s ≤ C)
    (hsat : ∀ c ∈ totE xs C base f t lo hi, ESat τ c)
    (hv : (totOut xs C base t lo hi s).val τ = true) :
    s ≤ cnt τ xs hi - cnt τ xs lo := by
  induction f generalizing t lo hi s with
  | zero =>
    have hb := TotMinCompl.output_size hv
    omega
  | succ f ih =>
    by_cases hz : s = 0
    · omega
    have hb := TotMinCompl.output_size hv
    by_cases hsmall : hi - lo ≤ 1
    · have hn : hi - lo = 1 := by omega
      have he : hi = lo + 1 := by omega
      have hs : s = 1 := by omega
      have hv' : (inp xs (lo + 1)).val τ = true := by
        simpa [totOut, hs, hn, inp, show lo + 1 ≤ xs.length by omega] using hv
      have ht := cnt_of_true hv'
      rw [he]
      omega
    · let mid := lo + (hi - lo) / 2
      have hlm : lo ≤ mid := by dsimp [mid]; omega
      have hmh : mid ≤ hi := by dsimp [mid]; omega
      have hfl : mid - lo ≤ f := by dsimp [mid]; omega
      have hfr : hi - mid ≤ f := by dsimp [mid]; omega
      have hsplit : ∀ c ∈ totNode xs C base t lo mid hi ++
          totE xs C base f (2 * t) lo mid ++
          totE xs C base f (2 * t + 1) mid hi, ESat τ c := by
        simpa only [totE, if_neg hsmall] using hsat
      have hleft : ∀ c ∈ totE xs C base f (2 * t) lo mid, ESat τ c := by
        intro c hm
        exact hsplit c (List.mem_append_left _ (List.mem_append_right _ hm))
      have hright : ∀ c ∈ totE xs C base f (2 * t + 1) mid hi, ESat τ c := by
        intro c hm
        exact hsplit c (List.mem_append_right _ hm)
      have hnode : ∀ c ∈ totNode xs C base t lo mid hi, ESat τ c := by
        intro c hm
        exact hsplit c (List.mem_append_left _ (List.mem_append_left _ hm))
      by_contra hbad
      let ca := cnt τ xs mid - cnt τ xs lo
      let cb := cnt τ xs hi - cnt τ xs mid
      have hca : ca ≤ mid - lo := TotMinCompl.count_gap τ xs hlm
      have hcb : cb ≤ hi - mid := TotMinCompl.count_gap τ xs hmh
      have hml := cnt_mono τ xs hlm
      have hmr := cnt_mono τ xs hmh
      have hsum : ca + cb < s := by dsimp [ca, cb]; omega
      let a := min (mid - lo) (s - 1 - cb)
      let b := s - 1 - a
      have ha : a ≤ mid - lo := min_le_left _ _
      have hac : ca ≤ a := by dsimp [a]; omega
      have has : a ≤ s - 1 - cb := min_le_right _ _
      have hab : a + b + 1 = s := by dsimp [b]; omega
      have hbc : cb ≤ b := by dsimp [b]; omega
      have hbs : b ≤ hi - mid := by dsimp [a, b]; omega
      have haC : a + 1 ≤ C := by omega
      have hbC : b + 1 ≤ C := by omega
      have hcond : a + b + 1 ≤ min (hi - lo) C := by omega
      have hm : [(totOut xs C base t lo hi (a + b + 1)).neg,
          totOut xs C base (2 * t) lo mid (a + 1),
          totOut xs C base (2 * t + 1) mid hi (b + 1)] ∈
          totNode xs C base t lo mid hi := by
        unfold totNode
        apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
        apply List.mem_flatMap.mpr
        refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
        simp only [if_pos hcond, List.mem_singleton]
      obtain ⟨e, he, hev⟩ := hnode _ hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp [ELit.val_neg, hab, hv] at hev
      · have ht := ih hlm (by omega) hfl haC hleft hev
        change a + 1 ≤ ca at ht
        omega
      · have ht := ih hmh hh hfr hbC hright hev
        change b + 1 ≤ cb at ht
        omega

end TotMinCompl

/-- **Completeness** (totalizer, at least). -/
theorem totAtLeast_complete {τ : ℕ → Bool} {xs : List ℕ} {k base : ℕ}
    (hsat : CnfSat τ (totAtLeast xs k base)) : k ≤ cnt τ xs xs.length := by
  have hall := build_complete hsat
  have ht : ∀ c ∈ totE xs k base xs.length 1 0 xs.length, ESat τ c := by
    intro c hc
    exact hall c (List.mem_append_left _ hc)
  have hu : ESat τ [totOut xs k base 1 0 xs.length k] :=
    hall _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hv : (totOut xs k base 1 0 xs.length k).val τ = true := by
    simpa only [ESat, List.mem_singleton, exists_eq_left] using hu
  have hb := TotMinCompl.output_count (Nat.zero_le xs.length) (le_refl xs.length)
    (by omega : xs.length - 0 ≤ xs.length) (le_refl k) ht hv
  simpa only [cnt, Nat.sub_zero] using hb

/-! ## 11. Family CNFs with the other counters

The shape of `familyCNF` (incompatible pairs, then forbidden sets, then the counter) with pysat's
`CardEnc.atleast(…, seqcounter, top_id = n)` (pysat) or the down counter
(registers from `n + 1`). Each has its bridge theorem. -/

/-- Non-edges, forbidden sets, then pysat's seqcounter at-least-`k` (top `n`). -/
def familyCNFp (n k : ℕ) (compat : ℕ → ℕ → Bool) (forb : List (List ℕ)) : List (List ℕ) :=
  nonEdgeClauses n compat ++ forbClauses forb ++ pysatAtLeast (selectors n) k n

/-- Non-edges, forbidden sets, then The down counter's at-least-`k` encoding (registers from `n + 1`). -/
def familyCNFd (n k : ℕ) (compat : ℕ → ℕ → Bool) (forb : List (List ℕ)) : List (List ℕ) :=
  nonEdgeClauses n compat ++ forbClauses forb ++ seqAtLeastDown (selectors n) k (n + 1)

theorem selectors_vars (n : ℕ) : ∀ x ∈ selectors n, x / 2 ≤ n := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  simp only [List.mem_range] at hv
  unfold pl
  omega

/-- **Bridge theorem, pysat counter.** -/
theorem card_lt_of_unsat_p {n k : ℕ} {compat : ℕ → ℕ → Bool} {forb : List (List ℕ)}
    (hU : Unsat (familyCNFp n k compat forb)) (hfr : ∀ t ∈ forb, ∀ v ∈ t, v < n) (S : Finset ℕ)
    (hS : ∀ v ∈ S, v < n) (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → compat a b = true)
    (hf : ∀ t ∈ forb, ∃ v ∈ t, v ∉ S) : S.card < k := by
  by_contra hk
  simp only [not_lt] at hk
  obtain ⟨τ, hagree, hsat⟩ := pysatAtLeast_extend (xs := selectors n) (k := k) (top := n) (selModel S)
    (selectors_vars n) (by rw [selModel_cnt hS]; exact hk)
  apply hU τ
  unfold familyCNFp
  rw [cnfSat_append]
  refine ⟨?_, hsat⟩
  exact cnfSat_congr_on (fun v => v ≤ n)
    (by
      intro c hc l hl
      rcases List.mem_append.1 hc with hc | hc
      · exact varsLe_nonEdge n compat c hc l hl
      · exact varsLe_forb hfr c hc l hl) (fun v hv => hagree v hv) (selModel_spec hc hf)

/-- **Bridge theorem, down counter.** -/
theorem card_lt_of_unsat_d {n k : ℕ} {compat : ℕ → ℕ → Bool} {forb : List (List ℕ)}
    (hU : Unsat (familyCNFd n k compat forb)) (hfr : ∀ t ∈ forb, ∀ v ∈ t, v < n) (S : Finset ℕ)
    (hS : ∀ v ∈ S, v < n) (hc : ∀ a ∈ S, ∀ b ∈ S, a < b → compat a b = true)
    (hf : ∀ t ∈ forb, ∃ v ∈ t, v ∉ S) : S.card < k := by
  by_contra hk
  simp only [not_lt] at hk
  obtain ⟨τ, hagree, hsat⟩ := seqAtLeastDown_extend (xs := selectors n) (k := k) (base := n + 1) (selModel S)
    (fun x hx => by have := selectors_vars n x hx; omega) (by rw [selModel_cnt hS]; exact hk)
  apply hU τ
  unfold familyCNFd
  rw [cnfSat_append]
  refine ⟨?_, hsat⟩
  exact cnfSat_congr_on (fun v => v ≤ n)
    (by
      intro c hc l hl
      rcases List.mem_append.1 hc with hc | hc
      · exact varsLe_nonEdge n compat c hc l hl
      · exact varsLe_forb hfr c hc l hl) (fun v hv => hagree v (by omega)) (selModel_spec hc hf)

/-! ## 12. Bounded walks

`B d v` is the variable "some walk of `1 … d` present arcs leads from `u` to `v`" (`d = 1 … D`). Clauses, for
`d = 1 … D` and every arc `(x, y, g)` (in that order): `¬g ∨ B d y` if `x = u`, and `¬B (d-1) x ∨ ¬g ∨ B d y` if
`d ≥ 2`. Add units such as `¬B D u` ("no closed walk of length at most `D` through `u`") as needed. -/

/-- The bounded-walk clauses from source `u` up to length `D`. -/
def walkClauses (arcs : List (ℕ × ℕ × List ℕ)) (B : ℕ → ℕ → ℕ) (u D : ℕ) : List (List ℕ) :=
  (List.range D).flatMap fun d0 => arcs.flatMap fun a =>
    (if a.1 = u then [a.2.2.map compl ++ [pl (B (d0 + 1) a.2.1)]] else []) ++
    (if d0 = 0 then [] else [[nl (B d0 a.1)] ++ a.2.2.map compl ++ [pl (B (d0 + 1) a.2.1)]])

/-- A walk of exactly `m ≥ 1` present arcs from `u` to `v`. -/
def WalkLen (τ : ℕ → Bool) (arcs : List (ℕ × ℕ × List ℕ)) (u : ℕ) : ℕ → ℕ → Prop
  | 0, _ => False
  | 1, v => Active τ arcs u v
  | m + 2, v => ∃ x, WalkLen τ arcs u (m + 1) x ∧ Active τ arcs x v

/-- **Extension theorem**: setting `B d v` to "a walk of length `1 … d` reaches `v`" satisfies every clause; the
variables `0 … top` keep their values. -/
theorem walkClauses_extend (arcs : List (ℕ × ℕ × List ℕ)) (B : ℕ → ℕ → ℕ) (u D top : ℕ) (τ0 : ℕ → Bool)
    (hB : ∀ d v, top < B d v) (hinj : ∀ d v d' v', B d v = B d' v' → d = d' ∧ v = v')
    (hg : ∀ a ∈ arcs, ∀ g ∈ a.2.2, g / 2 ≤ top) :
    ∃ τ : ℕ → Bool, (∀ v ≤ top, τ v = τ0 v) ∧ CnfSat τ (walkClauses arcs B u D) ∧
      ∀ d v, τ (B d v) = true ↔ ∃ m, 1 ≤ m ∧ m ≤ d ∧ WalkLen τ0 arcs u m v := by
  classical
  let val : ℕ × ℕ → Bool := fun p =>
    decide (∃ m, 1 ≤ m ∧ m ≤ p.1 ∧ WalkLen τ0 arcs u m p.2)
  let τ := extend (fun _ : ℕ × ℕ => True) (fun p => B p.1 p.2) val τ0
  have hval : ∀ d v, τ (B d v) =
      decide (∃ m, 1 ≤ m ∧ m ≤ d ∧ WalkLen τ0 arcs u m v) := by
    intro d v
    apply extend_lay (p := (d, v))
    · intro p q _ _ he
      obtain ⟨hd, hv⟩ := hinj p.1 p.2 q.1 q.2 he
      exact Prod.ext hd hv
    · trivial
  have hagree : ∀ v ≤ top, τ v = τ0 v := by
    intro v hv
    apply extend_other
    intro p _ hp
    have := hB p.1 p.2
    omega
  refine ⟨τ, hagree, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, hd, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
    have hguard : ∀ g ∈ a.2.2, litVal τ g = litVal τ0 g := by
      intro g hmem
      exact litVal_congr (hagree _ (hg a ha g hmem))
    have hcl : ∀ pre : List ℕ,
        ((∀ g ∈ a.2.2, litVal τ0 g = true) →
          ClauseSat τ (pre ++ a.2.2.map compl ++ [pl (B (d + 1) a.2.1)])) →
        ClauseSat τ (pre ++ a.2.2.map compl ++ [pl (B (d + 1) a.2.1)]) := by
      intro pre hs
      by_cases hall : ∀ g ∈ a.2.2, litVal τ0 g = true
      · exact hs hall
      · push Not at hall
        obtain ⟨g, hmem, hfalse⟩ := hall
        refine ⟨compl g, ?_, ?_⟩
        · exact List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.2 ⟨g, hmem, rfl⟩))
        · rw [litVal_compl, hguard g hmem]
          cases hv : litVal τ0 g <;> simp [hv] at hfalse ⊢
    rcases List.mem_append.1 hc with hc | hc
    · by_cases hx : a.1 = u
      · simp only [if_pos hx, List.mem_singleton] at hc
        subst c
        apply hcl []
        intro hall
        have hw : WalkLen τ0 arcs u 1 a.2.1 := by
          exact ⟨a, ha, hx, rfl, hall⟩
        have hy : ∃ m, 1 ≤ m ∧ m ≤ d + 1 ∧ WalkLen τ0 arcs u m a.2.1 :=
          ⟨1, by omega, by omega, hw⟩
        refine ⟨pl (B (d + 1) a.2.1), by simp, ?_⟩
        simp [hval, hy]
      · simp [hx] at hc
    · by_cases hd0 : d = 0
      · simp [hd0] at hc
      · simp only [if_neg hd0, List.mem_singleton] at hc
        subst c
        apply hcl [nl (B d a.1)]
        intro hall
        by_cases hp : ∃ m, 1 ≤ m ∧ m ≤ d ∧ WalkLen τ0 arcs u m a.1
        · obtain ⟨m, hm, hmd, hw⟩ := hp
          have harc : Active τ0 arcs a.1 a.2.1 := ⟨a, ha, rfl, rfl, hall⟩
          have hnext : WalkLen τ0 arcs u (m + 1) a.2.1 := by
            cases m with
            | zero => omega
            | succ n => exact ⟨a.1, hw, harc⟩
          have hy : ∃ k, 1 ≤ k ∧ k ≤ d + 1 ∧ WalkLen τ0 arcs u k a.2.1 :=
            ⟨m + 1, by omega, by omega, hnext⟩
          refine ⟨pl (B (d + 1) a.2.1), by simp, ?_⟩
          simp [hval, hy]
        · refine ⟨nl (B d a.1), by simp, ?_⟩
          simp [hval, hp]
  · intro d v
    rw [hval]
    simp only [decide_eq_true_eq]

/-- **Completeness**: in any satisfying assignment a walk of length `m ≤ D` from `u` to `v` forces `B m v`. -/
theorem walkClauses_complete (arcs : List (ℕ × ℕ × List ℕ)) (B : ℕ → ℕ → ℕ) (u D : ℕ) (τ : ℕ → Bool)
    (hsat : CnfSat τ (walkClauses arcs B u D)) :
    ∀ m v, 1 ≤ m → m ≤ D → WalkLen τ arcs u m v → τ (B m v) = true := by
  intro m
  induction m with
  | zero =>
      intro v hm
      omega
  | succ m ih =>
      intro v hm hD hw
      cases m with
      | zero =>
          change Active τ arcs u v at hw
          obtain ⟨a, ha, hx, hy, hg⟩ := hw
          have hc : ClauseSat τ (a.2.2.map compl ++ [pl (B 1 a.2.1)]) := by
            apply hsat
            unfold walkClauses
            apply List.mem_flatMap.mpr
            refine ⟨0, List.mem_range.mpr (by omega), ?_⟩
            apply List.mem_flatMap.mpr
            refine ⟨a, ha, ?_⟩
            simp [hx]
          obtain ⟨l, hl, hv⟩ := hc
          rcases List.mem_append.mp hl with hl | hl
          · obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp hl
            rw [litVal_compl, hg g hmem] at hv
            simp at hv
          · have he : l = pl (B 1 a.2.1) := List.mem_singleton.mp hl
            rw [he, litVal_pl, hy] at hv
            exact hv
      | succ k =>
          change ∃ x, WalkLen τ arcs u (k + 1) x ∧ Active τ arcs x v at hw
          obtain ⟨x, hwalk, a, ha, hx, hy, hg⟩ := hw
          have hprev : τ (B (k + 1) a.1) = true := by
            rw [hx]
            exact ih x (by omega) (by omega) hwalk
          have hc : ClauseSat τ
              ([nl (B (k + 1) a.1)] ++ a.2.2.map compl ++ [pl (B (k + 2) a.2.1)]) := by
            apply hsat
            unfold walkClauses
            apply List.mem_flatMap.mpr
            refine ⟨k + 1, List.mem_range.mpr (by omega), ?_⟩
            apply List.mem_flatMap.mpr
            refine ⟨a, ha, ?_⟩
            apply List.mem_append_right
            simp
          obtain ⟨l, hl, hv⟩ := hc
          rw [List.mem_append, List.mem_append] at hl
          rcases hl with (hl | hl) | hl
          · have he : l = nl (B (k + 1) a.1) := List.mem_singleton.mp hl
            rw [he, litVal_nl, hprev] at hv
            simp at hv
          · obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp hl
            rw [litVal_compl, hg g hmem] at hv
            simp at hv
          · have he : l = pl (B (k + 2) a.2.1) := List.mem_singleton.mp hl
            rw [he, litVal_pl, hy] at hv
            exact hv
/-! ## 13. Order encodings

`geLit D G e v` is the literal `[ℓ_e ≥ v]` of the order ("ladder") encoding of a value `ℓ_e ∈ [0, D)`: TRUE for
`v = 0`, FALSE for `v ≥ D`, else the variable `G e v` (an order encoding's `ge`, whose thresholds `≤ 0` are TRUE: natural
subtraction `v - K` gives the same). `precLit O p q` is `[p precedes q]` with one variable `O a b` per pair `a < b`
(the order encoding's `prec`). Under the canonical assignment their values are `decide (v ≤ ℓ_e)` and
`decide (rk p < rk q)` (`geLit_val`, `precLit_val`), which turns each clause of such an encoding into a statement
about the labels and the order, proved by `omega`. The ladder and transitivity families are done here. -/

/-- `[ℓ_e ≥ v]` in the ladder encoding of values in `[0, D)`. -/
def geLit (D : ℕ) (G : ℕ → ℕ → ℕ) (e v : ℕ) : ELit :=
  if v = 0 then ELit.tt else if D ≤ v then ELit.ff else ELit.lit (pl (G e v))

/-- `[p precedes q]` (`p ≠ q`), one variable `O a b` per pair `a < b`. -/
def precLit (O : ℕ → ℕ → ℕ) (p q : ℕ) : ELit :=
  if p < q then ELit.lit (pl (O p q)) else ELit.lit (nl (O q p))

/-- Under an assignment that sets the ladder variables of `e` canonically for the value `ℓ < D`, the literal
`[ℓ_e ≥ v]` has the value `decide (v ≤ ℓ)`. -/
theorem geLit_val {D : ℕ} {G : ℕ → ℕ → ℕ} {τ : ℕ → Bool} {ℓ e : ℕ} (hℓ : ℓ < D)
    (hG : ∀ w, 1 ≤ w → w < D → τ (G e w) = decide (w ≤ ℓ)) (v : ℕ) :
    (geLit D G e v).val τ = decide (v ≤ ℓ) := by
  unfold geLit
  split_ifs with h0 h1
  · subst h0; simp
  · simp only [ELit.val_ff]
    symm
    simp only [decide_eq_false_iff_not, not_le]
    omega
  · simp only [ELit.val_lit, litVal_pl]
    exact hG v (by omega) (by omega)

/-- Under an assignment that sets each `O a b` (`a < b`) to `decide (rk a < rk b)`, the literal `[p precedes q]`
has the value `decide (rk p < rk q)`, for distinct `p`, `q` of different ranks. -/
theorem precLit_val {O : ℕ → ℕ → ℕ} {τ : ℕ → Bool} {rk : ℕ → ℕ}
    (hO : ∀ a b, a < b → τ (O a b) = decide (rk a < rk b)) {p q : ℕ} (hpq : p ≠ q) (hrk : rk p ≠ rk q) :
    (precLit O p q).val τ = decide (rk p < rk q) := by
  unfold precLit
  split_ifs with h
  · simp only [ELit.val_lit, litVal_pl]
    exact hO p q h
  · simp only [ELit.val_lit, litVal_nl]
    rw [hO q p (by omega)]
    by_cases h2 : rk q < rk p
    · simp [h2, show ¬ rk p < rk q by omega]
    · simp [h2, show rk p < rk q by omega]

/-- The ladder clause `[ℓ_e ≥ v + 1] → [ℓ_e ≥ v]` holds canonically. -/
theorem ladder_esat {D : ℕ} {G : ℕ → ℕ → ℕ} {τ : ℕ → Bool} {ℓ e : ℕ} (hℓ : ℓ < D)
    (hG : ∀ w, 1 ≤ w → w < D → τ (G e w) = decide (w ≤ ℓ)) (v : ℕ) :
    ESat τ [(geLit D G e (v + 1)).neg, geLit D G e v] := by
  by_cases h : v ≤ ℓ
  · exact ⟨geLit D G e v, by simp, by rw [geLit_val hℓ hG]; simp [h]⟩
  · exact ⟨(geLit D G e (v + 1)).neg, by simp, by
      rw [ELit.val_neg, geLit_val hℓ hG]; simp; omega⟩

/-- The transitivity clause `[p ≺ q] ∧ [q ≺ r] → [p ≺ r]` holds canonically (distinct members, injective ranks). -/
theorem trans_esat {O : ℕ → ℕ → ℕ} {τ : ℕ → Bool} {rk : ℕ → ℕ}
    (hO : ∀ a b, a < b → τ (O a b) = decide (rk a < rk b)) {p q r : ℕ} (hpq : p ≠ q) (hqr : q ≠ r)
    (hpr : p ≠ r) (hrk : ∀ a b, a ≠ b → rk a ≠ rk b) :
    ESat τ [(precLit O p q).neg, (precLit O q r).neg, precLit O p r] := by
  have e1 := precLit_val hO hpq (hrk p q hpq)
  have e2 := precLit_val hO hqr (hrk q r hqr)
  have e3 := precLit_val hO hpr (hrk p r hpr)
  by_cases h1 : rk p < rk q
  · by_cases h2 : rk q < rk r
    · exact ⟨precLit O p r, by simp, by rw [e3]; simp; omega⟩
    · exact ⟨(precLit O q r).neg, by simp, by rw [ELit.val_neg, e2]; simp [h2]⟩
  · exact ⟨(precLit O p q).neg, by simp, by rw [ELit.val_neg, e1]; simp [h1]⟩

end SatEncodings
