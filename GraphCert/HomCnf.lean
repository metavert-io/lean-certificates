import GraphCert.ColorCnf

/-!
# GraphCert.HomCnf: a verified CNF encoder for graph homomorphisms

`homCNF n m E F` says "there is a homomorphism `ofEdges n E →g ofEdges m F`". Variable `cellVar m v w` means
"`v` is mapped to `w`". Clauses, in this order (mirrored by `tools/graphcert/graphcert.py hom-cnf`):

1. `homALO`: for each vertex `v < n`, `x(v,0) ∨ … ∨ x(v,m-1)`;
2. `homEdge`: for each edge `(a, b)` of `E` with distinct ends below `n` (list order), each `w < m` and each
   `w' < m` with `w = w'` or `w w'` not an edge of `F` (increasing `w'`), the clause `¬x(a,w) ∨ ¬x(b,w')`.

`isEmpty_hom_of_unsat`: if the CNF is unsatisfiable there is no homomorphism. With `F` the complete graph on
`m` vertices this is `m`-colouring (`colorCNF` is the smaller encoding for that case, with symmetry breaking).
-/

namespace GraphCert

open SimpleGraph SatEncodings

/-- `w` and `w'` cannot be the images of the two ends of an edge. -/
def badPair (F : List (ℕ × ℕ)) (w w' : ℕ) : Bool := w == w' || !adjB F w w'

/-- At least one image per vertex. -/
def homALO (n m : ℕ) : List (List ℕ) :=
  (List.range n).map fun v => (List.range m).map fun w => pl (cellVar m v w)

/-- No edge is mapped onto a bad pair. -/
def homEdge (n m : ℕ) (E F : List (ℕ × ℕ)) : List (List ℕ) :=
  (goodEdges n E).flatMap fun e => (List.range m).flatMap fun w =>
    ((List.range m).filter fun w' => badPair F w w').map fun w' => [nl (cellVar m e.1 w), nl (cellVar m e.2 w')]

/-- "There is a homomorphism `ofEdges n E →g ofEdges m F`". -/
def homCNF (n m : ℕ) (E F : List (ℕ × ℕ)) : List (List ℕ) := homALO n m ++ homEdge n m E F

/-- A homomorphism satisfies `homCNF` (through the table of its values). -/
theorem homCNF_sat {n m : ℕ} {E F : List (ℕ × ℕ)} (φ : ofEdges n E →g ofEdges m F) :
    CnfSat (tableAssign φ) (homCNF n m E F) := by
  unfold homCNF
  rw [cnfSat_append]
  refine ⟨?_, ?_⟩
  · intro cl hcl
    simp only [homALO, List.mem_map, List.mem_range] at hcl
    obtain ⟨v, hv, rfl⟩ := hcl
    refine ⟨pl (cellVar m v (φ ⟨v, hv⟩).val), List.mem_map.2 ⟨_, List.mem_range.2 (φ ⟨v, hv⟩).isLt, rfl⟩, ?_⟩
    rw [litVal_pl, tableAssign_cell φ hv (φ ⟨v, hv⟩).isLt]
    simp
  · intro cl hcl
    simp only [homEdge, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter] at hcl
    obtain ⟨e, he, w, hw, w', ⟨hw', hbad⟩, rfl⟩ := hcl
    obtain ⟨heE, hne, h1, h2⟩ := mem_goodEdges.1 he
    have hadj : (ofEdges m F).Adj (φ ⟨e.1, h1⟩) (φ ⟨e.2, h2⟩) := φ.map_rel (ofEdges_adj_of_mem heE hne h1 h2)
    by_cases hc1 : (φ ⟨e.1, h1⟩).val = w
    · refine ⟨nl (cellVar m e.2 w'), by simp, ?_⟩
      rw [litVal_nl, tableAssign_cell φ h2 hw']
      by_cases hc2 : (φ ⟨e.2, h2⟩).val = w'
      · exfalso
        obtain ⟨hne', hab⟩ := hadj
        rw [hc1, hc2] at hab
        have hww : w ≠ w' := fun h => hne' (Fin.ext (by rw [hc1, hc2, h]))
        simp [badPair, hww, hab] at hbad
      · simp [hc2]
    · refine ⟨nl (cellVar m e.1 w), by simp, ?_⟩
      rw [litVal_nl, tableAssign_cell φ h1 hw]
      simp [hc1]

/-- **The bridge.** An unsatisfiable `homCNF n m E F`: no homomorphism `ofEdges n E →g ofEdges m F`. -/
theorem isEmpty_hom_of_unsat {n m : ℕ} {E F : List (ℕ × ℕ)} (hU : Unsat (homCNF n m E F)) :
    IsEmpty (ofEdges n E →g ofEdges m F) :=
  ⟨fun φ => hU _ (homCNF_sat φ)⟩

/-- The same, with the LRAT certificate checked by the kernel's replay. -/
theorem isEmpty_hom_of_checkL {n m : ℕ} {E F : List (ℕ × ℕ)} {steps : List ℕ}
    (hcert : SatGlue.checkL (homCNF n m E F) steps = true) : IsEmpty (ofEdges n E →g ofEdges m F) :=
  isEmpty_hom_of_unsat (SatGlue.checkL_sound _ _ hcert)

end GraphCert
