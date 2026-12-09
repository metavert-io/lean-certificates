import SatCert.KernelLrat
import SatCert.Encodings

/-!
# SatGlue: `KernelLrat`'s checker on a CNF that Lean generates

`checkL F steps` loads every clause of `F` under its DIMACS identifier (clause `j` of `F` is `j`,
1-based) and runs the proof steps with implicit identifiers `|F| + 1, |F| + 2, …` (`tools/sat/lrat2lean.py`
writes the steps in that form). `checkL_sound`: acceptance means `SatEncodings.Unsat F`.
Run it as `theorem cert : SatGlue.checkL F steps = true := by decide +kernel`.
-/

namespace SatGlue

open KernelLrat

noncomputable section

/-- The length of a clause list, by its recursor. -/
def lenL (F : List (List Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) F

/-- Load the clauses of `F` under the identifiers `i, i + 1, …`, forcing each insertion (strict tries). -/
def loadLS (F : List (List Nat)) : Nat → Tr → Tr :=
  List.rec (motive := fun _ => Nat → Tr → Tr) (fun _ db => db)
    (fun c _ ih i db => Tr.casesOn (motive := fun _ => Tr) (db.insS i c) (ih (Nat.succ i) .nil)
      (fun v l r => ih (Nat.succ i) (.node v l r))) F

/-- The checker for a whole CNF given as a Lean list. -/
def checkL (F : List (List Nat)) (steps : List Nat) : Bool :=
  runIS (len steps) steps (Nat.succ (lenL F)) (loadLS F 1 .nil)

theorem loadLS_sound {τ : Nat → Bool} : ∀ (F : List (List Nat)) (i : Nat) (db : Tr), AllSat τ db →
    (∀ c ∈ F, ClauseSat τ c) → AllSat τ (loadLS F i db) := by
  intro F
  induction F with
  | nil => intro i db hdb _; exact hdb
  | cons c F ih =>
    intro i db hdb hF
    show AllSat τ (Tr.casesOn (motive := fun _ => Tr) (db.insS i c) (loadLS F (Nat.succ i) .nil)
      (fun v l r => loadLS F (Nat.succ i) (.node v l r)))
    rw [force_eq (db.insS i c) (fun X => loadLS F (Nat.succ i) X), insS_eq]
    exact ih _ _ (ins_sound (hF c List.mem_cons_self) db i hdb)
      (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))

/-- `KernelLrat`'s and `SatEncodings`' clause semantics are the same definition. -/
theorem clauseSat_iff (τ : Nat → Bool) (c : List Nat) :
    KernelLrat.ClauseSat τ c ↔ SatEncodings.ClauseSat τ c := Iff.rfl

/-- **Soundness**: an accepted certificate refutes the CNF. -/
theorem checkL_sound (F : List (List Nat)) (steps : List Nat) (h : checkL F steps = true) :
    SatEncodings.Unsat F := by
  intro τ hF
  unfold checkL at h
  rw [runIS_eq] at h
  exact runI_sound _ _ _ _ (loadLS_sound F 1 .nil trivial (fun c hc => (clauseSat_iff τ c).2 (hF c hc))) h

end

end SatGlue
