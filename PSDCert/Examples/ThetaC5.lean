import PSDCert.Basic

/-!
# ThetaC5

Lovász's theta bound for the 5-cycle: `θ(C₅) ≤ 22361/10000`, hence every independent set of `C₅` has at most
2 vertices (also stated for Mathlib's `cycleGraph 5`).
-/

namespace PSDCert.Examples.ThetaC5

open PSDCert

/-- The graph. -/
def adj : ℕ → ℕ → Bool := fun a b => (a + 1) % 5 == b || (b + 1) % 5 == a

set_option maxRecDepth 100000 in
/-- `M = t I - A`. -/
def cM : List (List ℚ) := [[(12361/10000 : ℚ), (89/233 : ℚ), (-1 : ℚ), (-1 : ℚ), (89/233 : ℚ)], [(89/233 : ℚ), (12361/10000 : ℚ), (89/233 : ℚ), (-1 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (89/233 : ℚ), (12361/10000 : ℚ), (89/233 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (-1 : ℚ), (89/233 : ℚ), (12361/10000 : ℚ), (89/233 : ℚ)], [(89/233 : ℚ), (-1 : ℚ), (-1 : ℚ), (89/233 : ℚ), (12361/10000 : ℚ)]]

set_option maxRecDepth 100000 in
/-- Its LDLᵀ factor. -/
def cL : List (List ℚ) := [[(1 : ℚ)], [(890000/2880113 : ℚ), (1 : ℚ)], [(-10000/12361 : ℚ), (4637000570000/7502950892769 : ℚ), (1 : ℚ)], [(-10000/12361 : ℚ), (-2330000/3770113 : ℚ), (399156964410000/977431625602897 : ℚ), (1 : ℚ)], [(890000/2880113 : ℚ), (-7502763290000/7502950892769 : ℚ), (-204923951770000/977431625602897 : ℚ), (200570000/388172769 : ℚ), (1 : ℚ)]]

set_option maxRecDepth 100000 in
/-- Its pivots. -/
def cD : List ℚ := [(12361/10000 : ℚ), (7502950892769/6710663290000 : ℚ), (4194985517609/75029508927690000 : ℚ), (121735936936487361/2277415687654750010000 : ℚ), (35438242897/904442551770000 : ℚ)]

theorem cert_ok : checkTheta 5 cM cL cD ((22361/10000 : ℚ)) adj = true := by decide +kernel

/-- Every independent set has at most `t` vertices. -/
theorem indep_card_le (S : Finset ℕ) (hS : ∀ a ∈ S, a < 5)
    (hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = false) : (S.card : ℚ) ≤ (22361/10000 : ℚ) :=
  theta_bound cert_ok S hS hind

end PSDCert.Examples.ThetaC5

namespace PSDCert.Examples.ThetaC5

/-- `α(C₅) ≤ 2`, from `θ(C₅) ≤ 22361/10000`. -/
theorem indep_card_le_two (S : Finset ℕ) (hS : ∀ a ∈ S, a < 5)
    (hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = false) : S.card ≤ 2 := by
  have h := indep_card_le S hS hind
  have h3 : (S.card : ℚ) < 3 := by linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h3)

/-- The same bound for Mathlib's cycle graph on `Fin 5`. -/
theorem cycleGraph_five (s : Finset (Fin 5))
    (hs : (SimpleGraph.cycleGraph 5).IsIndepSet (s : Set (Fin 5))) : s.card ≤ 2 := by
  have hadj : ∀ a b : Fin 5, ¬ (SimpleGraph.cycleGraph 5).Adj a b → adj a b = false := by decide
  have h := indep_card_le_two (s.map Fin.valEmbedding) (by simp) (by
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hadj a b (hs ha hb (fun h => hab (congrArg _ h))))
  simpa using h

end PSDCert.Examples.ThetaC5
