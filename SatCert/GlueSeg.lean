import SatCert.Glue

/-!
# SatGlueSeg: one LRAT proof in segments, against a CNF that Lean generates

Segment `j` loads the whole CNF `F` (clause `j` = DIMACS id `j`) and the interface clauses `lemIn` (explicit
`i, k, l₁ … l_k`, derived by earlier segments), runs its steps (implicit identifiers from `start`) and checks that
the interface clauses `lemOut` are in its database. Each segment is its own declaration, so the kernel's memory is
released in between. `tools/sat/lrat2lean.py --segments H` writes the data.
`checkSegL_sound`: `F` and `lemIn` satisfied ⇒ `lemOut` satisfied; `checkFinL_sound`: ⇒ `False`.

The segment machinery (`loadLem`, `runSeg`, `eqList`, `allStored` and their soundness) comes from the section
`E609Seg` of the segmented Erdős #609 proof (https://github.com/metavert-io/erdos-609-f4).
-/

namespace SatGlue

open KernelLrat

noncomputable section

/-- Load explicit clauses `i, k, l₁ … l_k`. -/
def loadLem (f : Nat) : List Nat → Tr → Tr :=
  Nat.rec (motive := fun _ => List Nat → Tr → Tr) (fun _ db => db)
    (fun _ ih l db => List.casesOn (motive := fun _ => Tr) l db
      (fun i rest => List.casesOn (motive := fun _ => Tr) rest db
        (fun k rest' => Prod.casesOn (motive := fun _ => Tr) (takeN k rest')
          (fun c rest'' => Tr.casesOn (motive := fun _ => Tr) (db.insS i c) (ih rest'' .nil)
            (fun v l r => ih rest'' (.node v l r)))))) f

/-- Run the steps; the final database once they are used up. -/
def runSeg (f : Nat) : List Nat → Nat → Tr → Option Tr :=
  Nat.rec (motive := fun _ => List Nat → Nat → Tr → Option Tr)
    (fun l _ db => List.casesOn (motive := fun _ => Option Tr) l (some db) (fun _ _ => none))
    (fun _ ih l i db => List.casesOn (motive := fun _ => Option Tr) l (some db)
      (fun k rest => Prod.casesOn (motive := fun _ => Option Tr) (takeN k rest)
        (fun c rest' => List.casesOn (motive := fun _ => Option Tr) rest' none
          (fun m rest'' => Prod.casesOn (motive := fun _ => Option Tr) (takeN m rest'')
            (fun hs rest3 => cond (rup db hs (markAll c 0))
              (Tr.casesOn (motive := fun _ => Option Tr) (db.insS i c) (ih rest3 (Nat.succ i) .nil)
                (fun v l r => ih rest3 (Nat.succ i) (.node v l r))) none))))) f

/-- Equality of two lists of numbers, by structural recursion (so the kernel can evaluate it). -/
def eqList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && eqList xs ys
  | _, _ => false

theorem eqList_eq : ∀ (a b : List Nat), eqList a b = true → a = b := by
  intro a
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons _ _ => exact absurd h (by simp [eqList])
  | cons x xs ih => intro b h; cases b with
    | nil => exact absurd h (by simp [eqList])
    | cons y ys =>
      simp only [eqList, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih ys h.2]

/-- Every listed clause `i, k, l₁ … l_k` is nonempty and stored at `i`. -/
def allStored (db : Tr) : Nat → List Nat → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | _ + 1, [_] => true
  | f + 1, i :: k :: rest => !(List.isEmpty (db.get i)) && eqList (db.get i) (takeN k rest).1 &&
      allStored db f (takeN k rest).2

/-- One middle segment. -/
def checkSegL (F : List (List Nat)) (lemIn steps : List Nat) (start : Nat) (lemOut : List Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool)
    (runSeg (len steps) steps start (loadLem (len lemIn) lemIn (loadLS F 1 .nil)))
    false (fun db => allStored db (len lemOut) lemOut)

/-- The last segment: it derives the empty clause. -/
def checkFinL (F : List (List Nat)) (lemIn steps : List Nat) (start : Nat) : Bool :=
  runIS (len steps) steps start (loadLem (len lemIn) lemIn (loadLS F 1 .nil))

/-! ## Soundness -/

theorem loadLem_sound {τ : Nat → Bool} : ∀ (f : Nat) (l : List Nat) (db : Tr), AllSat τ db →
    (∀ c ∈ coreList f l, ClauseSat τ c) → AllSat τ (loadLem f l db) := by
  intro f
  induction f with
  | zero => intro l db h _; exact h
  | succ f ih =>
    intro l db hdb hc
    match l, hc with
    | [], _ => exact hdb
    | [_], _ => exact hdb
    | i :: k :: rest, hc =>
      have hc' : ∀ c ∈ (takeN k rest).1 :: coreList f (takeN k rest).2, ClauseSat τ c := hc
      show AllSat τ (Tr.casesOn (motive := fun _ => Tr) (db.insS i (takeN k rest).1) (loadLem f (takeN k rest).2 .nil)
        (fun v l r => loadLem f (takeN k rest).2 (.node v l r)))
      rw [force_eq (db.insS i (takeN k rest).1) (fun X => loadLem f (takeN k rest).2 X), insS_eq]
      exact ih _ _ (ins_sound (hc' _ List.mem_cons_self) db i hdb) (fun c h => hc' c (List.mem_cons_of_mem _ h))

theorem runSeg_sound {τ : Nat → Bool} : ∀ (f : Nat) (steps : List Nat) (i : Nat) (db db' : Tr),
    AllSat τ db → runSeg f steps i db = some db' → AllSat τ db' := by
  intro f
  induction f with
  | zero =>
    intro steps i db db' hdb h
    cases steps with
    | nil => cases h; exact hdb
    | cons _ _ => exact absurd h (by simp [runSeg])
  | succ f ih =>
    intro steps i db db' hdb h
    match steps, h with
    | [], h => cases h; exact hdb
    | k :: rest, h =>
      have h' : Prod.casesOn (motive := fun _ => Option Tr) (takeN k rest)
        (fun c rest' => List.casesOn (motive := fun _ => Option Tr) rest' none
          (fun m rest'' => Prod.casesOn (motive := fun _ => Option Tr) (takeN m rest'')
            (fun hs rest3 => cond (rup db hs (markAll c 0))
              (Tr.casesOn (motive := fun _ => Option Tr) (db.insS i c) (runSeg f rest3 (Nat.succ i) .nil)
                (fun v l r => runSeg f rest3 (Nat.succ i) (.node v l r))) none))) = some db' := h
      revert h'
      generalize takeN k rest = p
      obtain ⟨c, rest'⟩ := p
      intro h'
      cases rest' with
      | nil => exact absurd h' (by simp)
      | cons m rest'' =>
        have h'' : Prod.casesOn (motive := fun _ => Option Tr) (takeN m rest'')
            (fun hs rest3 => cond (rup db hs (markAll c 0))
              (Tr.casesOn (motive := fun _ => Option Tr) (db.insS i c) (runSeg f rest3 (Nat.succ i) .nil)
                (fun v l r => runSeg f rest3 (Nat.succ i) (.node v l r))) none) = some db' := h'
        revert h''
        generalize takeN m rest'' = p2
        obtain ⟨hs, rest3⟩ := p2
        intro h''
        have h3 : cond (rup db hs (markAll c 0))
              (Tr.casesOn (motive := fun _ => Option Tr) (db.insS i c) (runSeg f rest3 (Nat.succ i) .nil)
                (fun v l r => runSeg f rest3 (Nat.succ i) (.node v l r))) none = some db' := h''
        cases hr : rup db hs (markAll c 0)
        · rw [hr] at h3; exact absurd h3 (by simp)
        · rw [hr] at h3
          have h4 : Tr.casesOn (motive := fun _ => Option Tr) (db.insS i c) (runSeg f rest3 (Nat.succ i) .nil)
              (fun v l r => runSeg f rest3 (Nat.succ i) (.node v l r)) = some db' := h3
          rw [force_eq (db.insS i c) (fun X => runSeg f rest3 (Nat.succ i) X), insS_eq] at h4
          exact ih rest3 _ _ db' (ins_sound (rup_clause_sound hdb c hs hr) db i hdb) h4

theorem allStored_sound {τ : Nat → Bool} (db : Tr) (hdb : AllSat τ db) :
    ∀ (f : Nat) (l : List Nat), allStored db f l = true → ∀ c ∈ coreList f l, ClauseSat τ c := by
  intro f
  induction f with
  | zero => intro l _ c hc; exact absurd hc (by rw [show coreList 0 l = [] from rfl]; simp)
  | succ f ih =>
    intro l h c hc
    match l, h, hc with
    | [], _, hc => exact absurd hc (by simp [coreList])
    | [_], _, hc => exact absurd hc (by simp [coreList])
    | i :: k :: rest, h, hc =>
      have h' : (!(List.isEmpty (db.get i)) && eqList (db.get i) (takeN k rest).1 &&
          allStored db f (takeN k rest).2) = true := h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
      obtain ⟨⟨hk, heq⟩, hrest⟩ := h'
      have hc' : c ∈ (takeN k rest).1 :: coreList f (takeN k rest).2 := hc
      rcases List.mem_cons.1 hc' with rfl | hc''
      · have he := eqList_eq _ _ heq
        have hne : db.get i ≠ [] := by
          intro h0; rw [h0] at hk; exact absurd hk (by decide)
        rw [← he]
        exact get_sound db i hdb hne
      · exact ih _ hrest c hc''

/-- **Soundness of a middle segment.** If `checkSegL F lemIn steps start lemOut` accepts, every assignment that
satisfies the CNF `F` and the incoming interface clauses `lemIn` also satisfies the outgoing interface clauses
`lemOut`. -/
theorem checkSegL_sound (F : List (List Nat)) (lemIn steps : List Nat) (start : Nat) (lemOut : List Nat)
    (h : checkSegL F lemIn steps start lemOut = true) (τ : Nat → Bool) (hF : SatEncodings.CnfSat τ F)
    (hin : ∀ c ∈ coreList (len lemIn) lemIn, ClauseSat τ c) :
    ∀ c ∈ coreList (len lemOut) lemOut, ClauseSat τ c := by
  have hdb : AllSat τ (loadLem (len lemIn) lemIn (loadLS F 1 .nil)) :=
    loadLem_sound _ _ _ (loadLS_sound F 1 .nil trivial (fun c hc => (clauseSat_iff τ c).2 (hF c hc))) hin
  unfold checkSegL at h
  revert h
  cases hr : runSeg (len steps) steps start (loadLem (len lemIn) lemIn (loadLS F 1 .nil)) with
  | none => intro h; exact absurd h (by simp)
  | some db =>
    intro h
    exact allStored_sound db (runSeg_sound _ _ _ _ _ hdb hr) _ _ h

/-- **Soundness of the last segment.** If `checkFinL F lemIn steps start` accepts, no assignment satisfies both
the CNF `F` and the interface clauses `lemIn`. -/
theorem checkFinL_sound (F : List (List Nat)) (lemIn steps : List Nat) (start : Nat)
    (h : checkFinL F lemIn steps start = true) (τ : Nat → Bool) (hF : SatEncodings.CnfSat τ F)
    (hin : ∀ c ∈ coreList (len lemIn) lemIn, ClauseSat τ c) : False := by
  have hdb : AllSat τ (loadLem (len lemIn) lemIn (loadLS F 1 .nil)) :=
    loadLem_sound _ _ _ (loadLS_sound F 1 .nil trivial (fun c hc => (clauseSat_iff τ c).2 (hF c hc))) hin
  unfold checkFinL at h
  rw [runIS_eq] at h
  exact runI_sound _ _ _ _ hdb h

theorem coreList_nil' (f : Nat) : coreList f [] = [] := by cases f <;> rfl

/-- The empty interface holds trivially. -/
theorem nil_sat (τ : Nat → Bool) : ∀ c ∈ coreList (len []) [], ClauseSat τ c := by
  intro c hc
  rw [coreList_nil'] at hc
  simp at hc

end

end SatGlue
