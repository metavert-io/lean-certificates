import GraphCert.ColorCnf

/-!
# GraphCert.IndepCnf: independence and clique numbers from `familyCNF`

`SatEncodings.familyCNF n k compat []` says "some `k` vertices below `n` are pairwise compatible"
(Sinz's sequential counter for "at least `k`"; its soundness, `card_lt_of_unsat`, is proved in
`SatCert.Encodings`). With `compat = indepCompat E` (not adjacent) an unsatisfiable CNF bounds the
independence number; with `compat = adjB E` it bounds the clique number. The Python mirror is
`family_cnf` in `tools/sat/satenc.py` (`tools/graphcert/graphcert.py indep-cnf`, `clique-cnf`).
-/

namespace GraphCert

open SimpleGraph SatEncodings

/-- Two vertices may be in an independent set together when they are not adjacent. -/
def indepCompat (E : List (ℕ × ℕ)) (a b : ℕ) : Bool := !adjB E a b

/-- If `familyCNF n k (indepCompat E) []` is unsatisfiable, `ofEdges n E` has no independent set of size `k`. -/
theorem indepSetFree_of_unsat {n k : ℕ} {E : List (ℕ × ℕ)}
    (hU : Unsat (familyCNF n k (indepCompat E) [])) : (ofEdges n E).IndepSetFree k := by
  intro s hs
  have hlt := card_lt_of_unsat hU (by simp) (s.map Fin.valEmbedding)
    (by
      intro v hv
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
      exact w.isLt)
    (by
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
      have hxy : x ≠ y := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      have hn := hs.1 hx hy hxy
      show (!adjB E x.val y.val) = true
      cases h : adjB E x.val y.val
      · rfl
      · exact absurd ⟨hxy, h⟩ hn)
    (by simp)
  rw [Finset.card_map, hs.2] at hlt
  exact lt_irrefl _ hlt

/-- If `familyCNF n k (adjB E) []` is unsatisfiable, `ofEdges n E` has no clique of size `k`. -/
theorem cliqueFree_of_unsat {n k : ℕ} {E : List (ℕ × ℕ)} (hU : Unsat (familyCNF n k (adjB E) [])) :
    (ofEdges n E).CliqueFree k := by
  intro s hs
  have hlt := card_lt_of_unsat hU (by simp) (s.map Fin.valEmbedding)
    (by
      intro v hv
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hv
      exact w.isLt)
    (by
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
      have hxy : x ≠ y := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      exact (hs.1 hx hy hxy).2)
    (by simp)
  rw [Finset.card_map, hs.2] at hlt
  exact lt_irrefl _ hlt

/-- An independent-set table of size `a` and an unsatisfiable CNF for `a + 1`: the independence number is `a`. -/
theorem indepNum_eq_of_unsat {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (hS : indepOK n E S = true)
    (hU : Unsat (familyCNF n (S.length + 1) (indepCompat E) [])) : (ofEdges n E).indepNum = S.length :=
  indepNum_eq_of (isNIndepSet_of_indepOK hS) (indepSetFree_of_unsat hU)

/-- A clique table of size `w` and an unsatisfiable CNF for `w + 1`: the clique number is `w`. -/
theorem cliqueNum_eq_of_unsat {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} (hS : cliqueOK n E S = true)
    (hU : Unsat (familyCNF n (S.length + 1) (adjB E) [])) : (ofEdges n E).cliqueNum = S.length :=
  cliqueNum_eq_of (isNClique_of_cliqueOK hS) (cliqueFree_of_unsat hU)

/-- The independence-number bridge with the LRAT certificate replayed by the kernel. -/
theorem indepNum_eq_of_checkL {n : ℕ} {E : List (ℕ × ℕ)} {S steps : List ℕ} (hS : indepOK n E S = true)
    (hcert : SatGlue.checkL (familyCNF n (S.length + 1) (indepCompat E) []) steps = true) :
    (ofEdges n E).indepNum = S.length :=
  indepNum_eq_of_unsat hS (SatGlue.checkL_sound _ _ hcert)

/-- The clique-number bridge with the LRAT certificate replayed by the kernel. -/
theorem cliqueNum_eq_of_checkL {n : ℕ} {E : List (ℕ × ℕ)} {S steps : List ℕ} (hS : cliqueOK n E S = true)
    (hcert : SatGlue.checkL (familyCNF n (S.length + 1) (adjB E) []) steps = true) :
    (ofEdges n E).cliqueNum = S.length :=
  cliqueNum_eq_of_unsat hS (SatGlue.checkL_sound _ _ hcert)

end GraphCert
