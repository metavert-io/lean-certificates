import SatCert.Glue

/-!
# CspPoly: certified non-existence of polymorphisms satisfying minor identities

A (promise) template `(A, B)` has domains `{0, …, nA - 1}` and `{0, …, nB - 1}` and relations given by Boolean
membership tests on tuples written as lists. A minor condition `Σ` has function symbols with arities and identities
`s(x_{l 0}, …) ≈ t(x_{r 0}, …)`. We ask whether `Pol(A, B)` satisfies `Σ`.

The SAT encoding has one variable per (symbol `s`, input tuple `xs`, output `b`), `var nA nB ns s xs b`. Every clause
comes with a *reason* that a Boolean test (`Reason.valid`) checks:
* `alo s xs`: `s(xs)` takes some value;
* `amo s xs b c`: `s(xs)` does not take both `b` and `c`;
* `pol s ri rows bs`: the columns of `rows` (each row a tuple of relation `ri` in `A`) are not mapped onto the tuple
  `bs`, which is not in relation `ri` of `B`;
* `idn qi as b fwd`: under the assignment `as`, the two sides of identity `qi` agree on the value `b`.

`not_solves`: if a list of valid reasons gives an unsatisfiable CNF, no interpretation of the symbols by polymorphisms
satisfies `Σ`. Any list of valid reasons may be used, so a certificate needs only the clauses of an UNSAT core.
`no_pol_of_unsat` states the result for one symbol on `Fin` functions (`IsPol`, `Id1.Holds`).

Built on `SatCert`: the CNF semantics of `SatCert.Encodings` and the kernel LRAT replay of `SatCert.Glue`. The Python
mirror of the encoding is `tools/csp/cspenc.py`.
-/

namespace CspPoly

open SatEncodings (litVal ClauseSat CnfSat Unsat pl nl litVal_pl litVal_nl)

/-! ## 1. Tuples as lists, codes and variables -/

/-- `xs` is a tuple of length `r` over `{0, …, n - 1}`. -/
def ValidT (n r : ℕ) (xs : List ℕ) : Prop := xs.length = r ∧ ∀ v ∈ xs, v < n

/-- The Boolean test for `ValidT`. -/
def validT (n r : ℕ) (xs : List ℕ) : Bool := (xs.length == r) && xs.all (fun v => decide (v < n))

/-- The Boolean test `validT` decides `ValidT`. -/
theorem validT_iff {n r : ℕ} {xs : List ℕ} : validT n r xs = true ↔ ValidT n r xs := by
  unfold validT ValidT
  simp [List.all_eq_true]

theorem ValidT.getD_lt {n r j : ℕ} {xs : List ℕ} (h : ValidT n r xs) (hj : j < r) : xs.getD j 0 < n := by
  have hj' : j < xs.length := by rw [h.1]; exact hj
  rw [List.getD_eq_getElem _ _ hj']
  exact h.2 _ (List.getElem_mem hj')

/-- The base-`n` code of a tuple (little-endian). -/
def code (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + n * code n l

/-- Two tuples of the same length over `{0, …, n - 1}` with the same code are equal. -/
theorem code_inj {n : ℕ} : ∀ {xs ys : List ℕ}, xs.length = ys.length → (∀ v ∈ xs, v < n) →
    (∀ v ∈ ys, v < n) → code n xs = code n ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l, b :: m, hlen, hx, hy, h => by
    have ha : a < n := hx a List.mem_cons_self
    have hb : b < n := hy b List.mem_cons_self
    have hn : 0 < n := by omega
    simp only [code] at h
    have e1 : (a + n * code n l) % n = (b + n * code n m) % n := by rw [h]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb] at e1
    subst e1
    have e2 : n * code n l = n * code n m := by omega
    have e3 : code n l = code n m := Nat.eq_of_mul_eq_mul_left hn e2
    have := code_inj (n := n) (xs := l) (ys := m) (by simpa using hlen)
      (fun v hv => hx v (List.mem_cons_of_mem _ hv)) (fun v hv => hy v (List.mem_cons_of_mem _ hv)) e3
    rw [this]

/-- The SAT variable "symbol `s` (of `ns`) maps the input tuple `xs` to `b`" (outputs `< nB`). -/
def var (nA nB ns s : ℕ) (xs : List ℕ) (b : ℕ) : ℕ := 1 + ((code nA xs * ns + s) * nB + b)

theorem mul_add_inj {m x y a b : ℕ} (ha : a < m) (hb : b < m) (h : x * m + a = y * m + b) :
    x = y ∧ a = b := by
  have hm : 0 < m := by omega
  have e1 : (a + x * m) % m = (b + y * m) % m := by rw [Nat.add_comm a, Nat.add_comm b, h]
  have e2 : (a + x * m) / m = (b + y * m) / m := by rw [Nat.add_comm a, Nat.add_comm b, h]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at e1
  rw [Nat.add_mul_div_right _ _ hm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb] at e2
  omega

/-- `var` is injective on valid arguments: equal variables have the same symbol, the same input code and the same
output. -/
theorem var_inj {nA nB ns s s' b b' : ℕ} {xs xs' : List ℕ} (hs : s < ns) (hs' : s' < ns) (hb : b < nB)
    (hb' : b' < nB) (h : var nA nB ns s xs b = var nA nB ns s' xs' b') :
    s = s' ∧ code nA xs = code nA xs' ∧ b = b' := by
  unfold var at h
  have h1 : (code nA xs * ns + s) * nB + b = (code nA xs' * ns + s') * nB + b' := by omega
  obtain ⟨h2, h3⟩ := mul_add_inj hb hb' h1
  obtain ⟨h4, h5⟩ := mul_add_inj hs hs' h2
  exact ⟨h5, h4, h3⟩

/-! ## 2. Templates, minor conditions and their semantics on lists -/

/-- A relation symbol of a template `(A, B)`: its arity and its membership tests in `A` and in `B`. -/
structure Rel where
  arity : ℕ
  memA : List ℕ → Bool
  memB : List ℕ → Bool

/-- A (promise) template `(A, B)` on `{0, …, nA - 1}` and `{0, …, nB - 1}`; `A = B` gives a CSP template. -/
structure Template where
  nA : ℕ
  nB : ℕ
  rels : List Rel

/-- The minor identity `s(x_{lhs 0}, x_{lhs 1}, …) ≈ t(x_{rhs 0}, …)` in the variables `x_0, …, x_{nv - 1}`. -/
structure Ident where
  nv : ℕ
  s : ℕ
  lhs : List ℕ
  t : ℕ
  rhs : List ℕ

/-- A minor condition: the arities of its symbols `0, 1, …` and its identities. -/
structure Cond where
  ar : List ℕ
  ids : List Ident

/-- The arity of symbol `s`. -/
def Cond.arOf (C : Cond) (s : ℕ) : ℕ := C.ar.getD s 0

/-- Column `j` of a list of rows. -/
def col (rows : List (List ℕ)) (j : ℕ) : List ℕ := rows.map (fun t => t.getD j 0)

/-- The tuple `(x_{vs 0}, x_{vs 1}, …)` for the assignment `as`. -/
def subst (as vs : List ℕ) : List ℕ := vs.map (fun i => as.getD i 0)

/-- The tuple obtained by applying symbol `s` to the columns `0, …, r - 1` of `rows`. -/
def image (G : ℕ → List ℕ → ℕ) (s r : ℕ) (rows : List (List ℕ)) : List ℕ :=
  (List.range r).map (fun j => G s (col rows j))

/-- `G` interprets every symbol of `C` by a polymorphism of `T`, and the identities of `C` hold. -/
structure Solves (T : Template) (C : Cond) (G : ℕ → List ℕ → ℕ) : Prop where
  range : ∀ s < C.ar.length, ∀ xs, ValidT T.nA (C.arOf s) xs → G s xs < T.nB
  pol : ∀ s < C.ar.length, ∀ R ∈ T.rels, ∀ rows : List (List ℕ), rows.length = C.arOf s →
    (∀ t ∈ rows, ValidT T.nA R.arity t ∧ R.memA t = true) → R.memB (image G s R.arity rows) = true
  ident : ∀ q ∈ C.ids, ∀ as, ValidT T.nA q.nv as → G q.s (subst as q.lhs) = G q.t (subst as q.rhs)

theorem col_valid {n r m j : ℕ} {rows : List (List ℕ)} (hlen : rows.length = m)
    (hrows : ∀ t ∈ rows, ValidT n r t) (hj : j < r) : ValidT n m (col rows j) := by
  refine ⟨by simp [col, hlen], ?_⟩
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
  exact (hrows t ht).getD_lt hj

theorem subst_valid {n nv r : ℕ} {as vs : List ℕ} (has : ValidT n nv as) (hvs : ValidT nv r vs) :
    ValidT n r (subst as vs) := by
  refine ⟨by simp [subst, hvs.1], ?_⟩
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
  exact has.getD_lt (hvs.2 i hi)

/-! ## 3. Reasons, clauses and soundness -/

/-- The reason for one clause of the encoding. -/
inductive Reason where
  | alo (s : ℕ) (xs : List ℕ)
  | amo (s : ℕ) (xs : List ℕ) (b c : ℕ)
  | pol (s ri : ℕ) (rows : List (List ℕ)) (bs : List ℕ)
  | idn (qi : ℕ) (as : List ℕ) (b : ℕ) (fwd : Bool)

/-- Remove repeated literals (the kernel checker needs clauses without repeats). -/
def dedupF (l : List ℕ) : List ℕ := l.foldr (fun a acc => if acc.contains a then acc else a :: acc) []

theorem mem_dedupF {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ∈ dedupF l
  | x :: l, h => by
    have hrec : dedupF (x :: l) = if (dedupF l).contains x then dedupF l else x :: dedupF l := rfl
    rw [hrec]
    rcases List.mem_cons.1 h with rfl | h'
    · split_ifs with hc
      · simpa using hc
      · exact List.mem_cons_self
    · have := mem_dedupF h'
      split_ifs
      · exact this
      · exact List.mem_cons_of_mem _ this

section Encoding

variable (T : Template) (C : Cond)

/-- The variable of `(s, xs, b)` for the template `T` and the condition `C`. -/
def V (s : ℕ) (xs : List ℕ) (b : ℕ) : ℕ := var T.nA T.nB C.ar.length s xs b

/-- The Boolean test that a reason is well formed and true of every solution. -/
def Reason.valid : Reason → Bool
  | .alo s xs => decide (s < C.ar.length) && validT T.nA (C.arOf s) xs
  | .amo s xs b c => decide (s < C.ar.length) && validT T.nA (C.arOf s) xs && decide (b < T.nB) &&
      decide (c < T.nB) && decide (b ≠ c)
  | .pol s ri rows bs => match T.rels[ri]? with
      | none => false
      | some R => decide (s < C.ar.length) && (rows.length == C.arOf s) &&
          rows.all (fun t => validT T.nA R.arity t && R.memA t) && validT T.nB R.arity bs && !R.memB bs
  | .idn qi as b _ => match C.ids[qi]? with
      | none => false
      | some q => decide (q.s < C.ar.length) && decide (q.t < C.ar.length) &&
          validT q.nv (C.arOf q.s) q.lhs && validT q.nv (C.arOf q.t) q.rhs &&
          validT T.nA q.nv as && decide (b < T.nB)

/-- The clause of a reason (literals `2v` and `2v + 1` as in KernelLrat). -/
def Reason.clause : Reason → List ℕ
  | .alo s xs => (List.range T.nB).map (fun b => pl (V T C s xs b))
  | .amo s xs b c => [nl (V T C s xs b), nl (V T C s xs c)]
  | .pol s ri rows bs => match T.rels[ri]? with
      | none => []
      | some R => dedupF ((List.range R.arity).map (fun j => nl (V T C s (col rows j) (bs.getD j 0))))
  | .idn qi as b fwd => match C.ids[qi]? with
      | none => []
      | some q => match fwd with
        | true => [nl (V T C q.s (subst as q.lhs) b), pl (V T C q.t (subst as q.rhs) b)]
        | false => [nl (V T C q.t (subst as q.rhs) b), pl (V T C q.s (subst as q.lhs) b)]

open Classical in
/-- The assignment read off a solution: `V s xs b` is true iff `G s xs = b`. -/
noncomputable def tau (G : ℕ → List ℕ → ℕ) (v : ℕ) : Bool :=
  decide (∃ s, s < C.ar.length ∧ ∃ xs, ValidT T.nA (C.arOf s) xs ∧ ∃ b, b < T.nB ∧ V T C s xs b = v ∧ G s xs = b)

open Classical in
theorem tau_V {G : ℕ → List ℕ → ℕ} {s : ℕ} {xs : List ℕ} {b : ℕ} (hs : s < C.ar.length)
    (hxs : ValidT T.nA (C.arOf s) xs) (hb : b < T.nB) :
    tau T C G (V T C s xs b) = decide (G s xs = b) := by
  unfold tau
  by_cases hG : G s xs = b
  · rw [show decide (G s xs = b) = true from decide_eq_true hG]
    exact decide_eq_true ⟨s, hs, xs, hxs, b, hb, rfl, hG⟩
  · rw [show decide (G s xs = b) = false from decide_eq_false hG]
    apply decide_eq_false
    rintro ⟨s', hs', xs', hxs', b', hb', hV, hG'⟩
    obtain ⟨e1, e2, e3⟩ := var_inj hs' hs hb' hb hV
    subst e1
    subst e3
    have : xs' = xs := code_inj (hxs'.1.trans hxs.1.symm) hxs'.2 hxs.2 e2
    subst this
    exact hG hG'

/-- The clause of every valid reason holds under the assignment `tau T C G` read off a solution `G`. -/
theorem clause_sat {G : ℕ → List ℕ → ℕ} (hG : Solves T C G) (r : Reason) (hr : r.valid T C = true) :
    ClauseSat (tau T C G) (r.clause T C) := by
  cases r with
  | alo s xs =>
    simp only [Reason.valid, Bool.and_eq_true, decide_eq_true_eq, validT_iff] at hr
    obtain ⟨hs, hxs⟩ := hr
    have hb := hG.range s hs xs hxs
    refine ⟨pl (V T C s xs (G s xs)), ?_, ?_⟩
    · exact List.mem_map.2 ⟨G s xs, List.mem_range.2 hb, rfl⟩
    · rw [litVal_pl, tau_V T C hs hxs hb]
      simp
  | amo s xs b c =>
    simp only [Reason.valid, Bool.and_eq_true, decide_eq_true_eq, validT_iff] at hr
    obtain ⟨⟨⟨⟨hs, hxs⟩, hb⟩, hc⟩, hbc⟩ := hr
    by_cases h : G s xs = b
    · refine ⟨nl (V T C s xs c), by simp [Reason.clause], ?_⟩
      rw [litVal_nl, tau_V T C hs hxs hc]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro h'
      exact hbc (h.symm.trans h')
    · refine ⟨nl (V T C s xs b), by simp [Reason.clause], ?_⟩
      rw [litVal_nl, tau_V T C hs hxs hb]
      simpa using h
  | pol s ri rows bs =>
    simp only [Reason.valid] at hr
    simp only [Reason.clause]
    cases hR : T.rels[ri]? with
    | none => simp [hR] at hr
    | some R =>
      simp only [hR, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, validT_iff,
        Bool.not_eq_true'] at hr
      obtain ⟨⟨⟨⟨hs, hlen⟩, hrows⟩, hbs⟩, hmemB⟩ := hr
      have hRmem : R ∈ T.rels := List.mem_of_getElem? hR
      have himg := hG.pol s hs R hRmem rows hlen hrows
      have hne : image G s R.arity rows ≠ bs := by
        intro e
        rw [e, hmemB] at himg
        exact Bool.false_ne_true himg
      have hlenI : (image G s R.arity rows).length = R.arity := by simp [image]
      obtain ⟨j, hj, hjne⟩ : ∃ j < R.arity, G s (col rows j) ≠ bs.getD j 0 := by
        by_contra hcon
        have hall : ∀ j < R.arity, G s (col rows j) = bs.getD j 0 :=
          fun j hj => by_contra (fun h => hcon ⟨j, hj, h⟩)
        apply hne
        apply List.ext_getElem (by rw [hlenI, hbs.1])
        intro n h1 h2
        have hn : n < R.arity := by rw [hlenI] at h1; exact h1
        simp only [image, List.getElem_map, List.getElem_range]
        rw [hall n hn, List.getD_eq_getElem _ _ h2]
      have hcol : ValidT T.nA (C.arOf s) (col rows j) := col_valid hlen (fun t ht => (hrows t ht).1) hj
      refine ⟨nl (V T C s (col rows j) (bs.getD j 0)), mem_dedupF (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩),
        ?_⟩
      rw [litVal_nl, tau_V T C hs hcol (hbs.getD_lt hj)]
      simpa using hjne
  | idn qi as b fwd =>
    simp only [Reason.valid] at hr
    simp only [Reason.clause]
    cases hq : C.ids[qi]? with
    | none => simp [hq] at hr
    | some q =>
      simp only [hq, Bool.and_eq_true, decide_eq_true_eq, validT_iff] at hr
      obtain ⟨⟨⟨⟨⟨hs, ht⟩, hl⟩, hrr⟩, has⟩, hb⟩ := hr
      have hqmem : q ∈ C.ids := List.mem_of_getElem? hq
      have heq := hG.ident q hqmem as has
      have hL : ValidT T.nA (C.arOf q.s) (subst as q.lhs) := subst_valid has hl
      have hRv : ValidT T.nA (C.arOf q.t) (subst as q.rhs) := subst_valid has hrr
      cases fwd with
      | true =>
        by_cases h : G q.s (subst as q.lhs) = b
        · refine ⟨pl (V T C q.t (subst as q.rhs) b), by simp, ?_⟩
          rw [litVal_pl, tau_V T C ht hRv hb]
          simp [← heq, h]
        · refine ⟨nl (V T C q.s (subst as q.lhs) b), by simp, ?_⟩
          rw [litVal_nl, tau_V T C hs hL hb]
          simpa using h
      | false =>
        by_cases h : G q.t (subst as q.rhs) = b
        · refine ⟨pl (V T C q.s (subst as q.lhs) b), by simp, ?_⟩
          rw [litVal_pl, tau_V T C hs hL hb]
          simp [heq, h]
        · refine ⟨nl (V T C q.t (subst as q.rhs) b), by simp, ?_⟩
          rw [litVal_nl, tau_V T C ht hRv hb]
          simpa using h

/-- **Soundness.** If valid reasons give an unsatisfiable CNF, no interpretation of the symbols of `C` by
polymorphisms of `T` satisfies the identities of `C`. -/
theorem not_solves (rs : List Reason) (hv : rs.all (fun r => r.valid T C) = true)
    (hU : Unsat (rs.map (fun r => r.clause T C))) : ¬ ∃ G, Solves T C G := by
  rintro ⟨G, hG⟩
  apply hU (tau T C G)
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  exact clause_sat T C hG r (List.all_eq_true.1 hv r hr)

end Encoding

/-! ## 4. Statements on `Fin` functions (one symbol) -/

/-- The values of a `Fin` tuple, as a list. -/
def vals {n r : ℕ} (x : Fin r → Fin n) : List ℕ := List.ofFn (fun j => (x j : ℕ))

/-- `f : A^m → B` is a polymorphism of the template `T`: it maps every `m`-tuple of tuples of a relation in `A`,
applied column by column, to a tuple of that relation in `B`. -/
def IsPol (T : Template) {m : ℕ} (f : (Fin m → Fin T.nA) → Fin T.nB) : Prop :=
  ∀ R ∈ T.rels, ∀ x : Fin m → Fin R.arity → Fin T.nA, (∀ k, R.memA (vals (x k)) = true) →
    R.memB (vals (fun j => f (fun k => x k j))) = true

/-- A minor identity for one `m`-ary symbol: `f(x_{lhs 0}, …, x_{lhs (m-1)}) ≈ f(x_{rhs 0}, …)`. -/
structure Id1 (m nv : ℕ) where
  lhs : Fin m → Fin nv
  rhs : Fin m → Fin nv

/-- The identity holds for `f`. -/
def Id1.Holds {nA nB m nv : ℕ} (q : Id1 m nv) (f : (Fin m → Fin nA) → Fin nB) : Prop :=
  ∀ x : Fin nv → Fin nA, f (fun i => x (q.lhs i)) = f (fun i => x (q.rhs i))

/-- The identity as an `Ident` of symbol `0`. -/
def Id1.toIdent {m nv : ℕ} (q : Id1 m nv) : Ident := ⟨nv, 0, vals q.lhs, 0, vals q.rhs⟩

/-- The minor condition with one `m`-ary symbol and the identities `qs`. -/
def cond1 (m nv : ℕ) (qs : List (Id1 m nv)) : Cond := ⟨[m], qs.map Id1.toIdent⟩

/-- Read a list as an `m`-ary input and apply `f`. -/
def liftL {n k r : ℕ} (hn : 0 < n) (f : (Fin r → Fin n) → Fin k) (xs : List ℕ) : ℕ :=
  (f (fun j => ⟨xs.getD j 0 % n, Nat.mod_lt _ hn⟩) : ℕ)

theorem vals_length {n r : ℕ} (x : Fin r → Fin n) : (vals x).length = r := by simp [vals]

theorem vals_getD {n r : ℕ} (x : Fin r → Fin n) (j : Fin r) : (vals x).getD j 0 = x j := by
  rw [List.getD_eq_getElem _ _ (by simp [vals])]
  simp [vals]

theorem ofFn_mod_eq {n r : ℕ} {t : List ℕ} (ht : ValidT n r t) :
    List.ofFn (fun j : Fin r => t.getD j 0 % n) = t := by
  apply List.ext_getElem (by simp [ht.1])
  intro i h1 h2
  simp only [List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h2, Nat.mod_eq_of_lt (ht.2 _ (List.getElem_mem h2))]

/-- A `Fin` polymorphism `f` satisfying the identities `qs` gives a list-level solution of `cond1 m nv qs`
(through `liftL`). -/
theorem solves_of_fin (T : Template) (hA : 0 < T.nA) {m nv : ℕ} (qs : List (Id1 m nv))
    (f : (Fin m → Fin T.nA) → Fin T.nB) (hf : IsPol T f) (hq : ∀ q ∈ qs, q.Holds f) :
    Solves T (cond1 m nv qs) (fun _ xs => liftL hA f xs) := by
  have har : (cond1 m nv qs).arOf 0 = m := rfl
  refine ⟨fun _ _ _ _ => (f _).isLt, ?_, ?_⟩
  · intro s hs R hR rows hlen hrows
    have hs0 : s = 0 := by simpa [cond1] using hs
    subst hs0
    rw [har] at hlen
    let x : Fin m → Fin R.arity → Fin T.nA := fun k j => ⟨(rows.getD k []).getD j 0 % T.nA, Nat.mod_lt _ hA⟩
    have hrowk : ∀ k : Fin m, ValidT T.nA R.arity (rows.getD k []) ∧ R.memA (rows.getD k []) = true := by
      intro k
      have hk : (k : ℕ) < rows.length := by rw [hlen]; exact k.isLt
      rw [List.getD_eq_getElem _ _ hk]
      exact hrows _ (List.getElem_mem hk)
    have hx : ∀ k, R.memA (vals (x k)) = true := by
      intro k
      have : vals (x k) = rows.getD k [] := ofFn_mod_eq (hrowk k).1
      rw [this]
      exact (hrowk k).2
    have h := hf R hR x hx
    have himg : image (fun _ xs => liftL hA f xs) 0 R.arity rows = vals (fun j => f (fun k => x k j)) := by
      apply List.ext_getElem (by simp [image, vals])
      intro j h1 h2
      have hj : j < R.arity := by simpa [image] using h1
      simp only [image, List.getElem_map, List.getElem_range, vals, List.getElem_ofFn, liftL]
      congr 2
      funext k
      apply Fin.ext
      have hk : (k : ℕ) < rows.length := by rw [hlen]; exact k.isLt
      simp only [x, col]
      rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getD_eq_getElem _ _ hk]
    rw [himg]
    exact h
  · intro q hqm as has
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hqm
    let x : Fin nv → Fin T.nA := fun i => ⟨as.getD i 0 % T.nA, Nat.mod_lt _ hA⟩
    have key : ∀ π : Fin m → Fin nv, liftL hA f (subst as (vals π)) = (f (fun i => x (π i)) : ℕ) := by
      intro π
      unfold liftL
      congr 2
      funext i
      apply Fin.ext
      simp only [x, subst]
      rw [List.getD_eq_getElem _ _ (by simp [vals]), List.getElem_map]
      simp [vals]
    show liftL hA f (subst as (vals q'.lhs)) = liftL hA f (subst as (vals q'.rhs))
    rw [key, key, hq q' hq' x]

/-- **Non-existence on `Fin` functions.** Valid reasons with an unsatisfiable CNF show that no `m`-ary
polymorphism of `T` satisfies the identities `qs`. -/
theorem no_pol_of_unsat (T : Template) (hA : 0 < T.nA) {m nv : ℕ} (qs : List (Id1 m nv)) (rs : List Reason)
    (hv : rs.all (fun r => r.valid T (cond1 m nv qs)) = true)
    (hU : Unsat (rs.map (fun r => r.clause T (cond1 m nv qs)))) :
    ¬ ∃ f : (Fin m → Fin T.nA) → Fin T.nB, IsPol T f ∧ ∀ q ∈ qs, q.Holds f := by
  rintro ⟨f, hf, hq⟩
  exact not_solves T _ rs hv hU ⟨_, solves_of_fin T hA qs f hf hq⟩

/-! ## 5. Digraph templates and named identities -/

/-- The template of a pair of digraphs given by Boolean edge tests. -/
def digraph (nA nB : ℕ) (EA EB : ℕ → ℕ → Bool) : Template :=
  ⟨nA, nB, [⟨2, fun t => EA (t.getD 0 0) (t.getD 1 0), fun t => EB (t.getD 0 0) (t.getD 1 0)⟩]⟩

@[simp] theorem vals_getD_zero {n : ℕ} (z : Fin 2 → Fin n) : (vals z).getD 0 0 = z 0 := vals_getD z 0

@[simp] theorem vals_getD_one {n : ℕ} (z : Fin 2 → Fin n) : (vals z).getD 1 0 = z 1 := vals_getD z 1

/-- Polymorphisms of digraph templates are the usual edge-preserving maps. -/
theorem isPol_digraph_iff {nA nB m : ℕ} {EA EB : ℕ → ℕ → Bool} (f : (Fin m → Fin nA) → Fin nB) :
    IsPol (digraph nA nB EA EB) f ↔
      ∀ x y : Fin m → Fin nA, (∀ k, EA (x k) (y k) = true) → EB (f x) (f y) = true := by
  constructor
  · intro h x y hxy
    exact h _ List.mem_cons_self (fun k => ![x k, y k]) (fun k => hxy k)
  · intro h R hR x hx
    simp only [digraph, List.mem_singleton] at hR
    subst hR
    exact h (fun k => x k 0) (fun k => x k 1) hx

/-- Siggers, 4-ary: `s(a, r, e, a) ≈ s(r, a, r, e)`. -/
def siggers4 : Id1 4 3 := ⟨![0, 1, 2, 0], ![1, 0, 1, 2]⟩

/-- Siggers, 6-ary (as in Barto–Bulín–Krokhin–Opršal, Def. 6.8): `s(x, y, x, z, y, z) ≈ s(y, x, z, x, z, y)`. -/
def siggers6 : Id1 6 3 := ⟨![0, 1, 0, 2, 1, 2], ![1, 0, 2, 0, 2, 1]⟩

/-- Olšák (Barto–Bulín–Krokhin–Opršal, Def. 6.1):
`o(x, x, y, y, y, x) ≈ o(x, y, x, y, x, y) ≈ o(y, x, x, x, y, y)`. -/
def olsak : List (Id1 6 2) := [⟨![0, 0, 1, 1, 1, 0], ![0, 1, 0, 1, 0, 1]⟩, ⟨![0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, 1, 1]⟩]

/-- `siggers4` holds for `f` exactly when `f(a, r, e, a) = f(r, a, r, e)` for all `a, r, e`. -/
theorem siggers4_holds_iff {nA nB : ℕ} (f : (Fin 4 → Fin nA) → Fin nB) :
    siggers4.Holds f ↔ ∀ a r e : Fin nA, f ![a, r, e, a] = f ![r, a, r, e] := by
  constructor
  · intro h a r e
    have := h ![a, r, e]
    convert this using 2 <;> (funext i; fin_cases i <;> rfl)
  · intro h x
    have := h (x 0) (x 1) (x 2)
    convert this using 2 <;> (funext i; fin_cases i <;> rfl)

/-- `siggers6` holds for `f` exactly when `f(x, y, x, z, y, z) = f(y, x, z, x, z, y)` for all `x, y, z`. -/
theorem siggers6_holds_iff {nA nB : ℕ} (f : (Fin 6 → Fin nA) → Fin nB) :
    siggers6.Holds f ↔ ∀ x y z : Fin nA, f ![x, y, x, z, y, z] = f ![y, x, z, x, z, y] := by
  constructor
  · intro h a b c
    have := h ![a, b, c]
    convert this using 2 <;> (funext i; fin_cases i <;> rfl)
  · intro h x
    have := h (x 0) (x 1) (x 2)
    convert this using 2 <;> (funext i; fin_cases i <;> rfl)

/-- Olšák's identities hold for `f` exactly when `f(x, x, y, y, y, x) = f(x, y, x, y, x, y) = f(y, x, x, x, y, y)`
for all `x, y`. -/
theorem olsak_holds_iff {nA nB : ℕ} (f : (Fin 6 → Fin nA) → Fin nB) :
    (∀ q ∈ olsak, q.Holds f) ↔ ∀ x y : Fin nA,
      f ![x, x, y, y, y, x] = f ![x, y, x, y, x, y] ∧ f ![x, y, x, y, x, y] = f ![y, x, x, x, y, y] := by
  simp only [olsak, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h1, h2⟩ a b
    refine ⟨?_, ?_⟩
    · have := h1 ![a, b]
      convert this using 2 <;> (funext i; fin_cases i <;> rfl)
    · have := h2 ![a, b]
      convert this using 2 <;> (funext i; fin_cases i <;> rfl)
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := (h (x 0) (x 1)).1
      convert this using 2 <;> (funext i; fin_cases i <;> rfl)
    · have := (h (x 0) (x 1)).2
      convert this using 2 <;> (funext i; fin_cases i <;> rfl)

/-- Cyclic of arity `k + 1`: `c(x_0, …, x_k) ≈ c(x_1, …, x_k, x_0)`. -/
def cyclic (k : ℕ) : Id1 (k + 1) (k + 1) := ⟨fun i => i, fun i => i + 1⟩

/-- `cyclic k` holds for `f` exactly when `f` is invariant under the cyclic shift of its arguments. -/
theorem cyclic_holds_iff {nA nB k : ℕ} (f : (Fin (k + 1) → Fin nA) → Fin nB) :
    (cyclic k).Holds f ↔ ∀ x : Fin (k + 1) → Fin nA, f x = f (fun i => x (i + 1)) := Iff.rfl

/-- Weak near-unanimity of arity `k`, as minor identities in `x = 0`, `y = 1`:
`w(y, x, …, x) ≈ w(x, y, x, …, x) ≈ … ≈ w(x, …, x, y)`. -/
def wnu (k : ℕ) : List (Id1 k 2) :=
  (List.range (k - 1)).map (fun i => ⟨fun j => if (j : ℕ) = i then 1 else 0, fun j => if (j : ℕ) = i + 1 then 1 else 0⟩)

/-! ## 6. Existence: checking explicit operation tables -/

/-- All lists of length `m` with entries from `L`. -/
def allLists {α : Type} (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => (allLists L m).flatMap (fun t => L.map (fun a => a :: t))

theorem mem_allLists {α : Type} {L : List α} :
    ∀ {m : ℕ} {xs : List α}, xs ∈ allLists L m ↔ xs.length = m ∧ ∀ a ∈ xs, a ∈ L
  | 0, [] => by simp [allLists]
  | 0, _ :: _ => by simp [allLists]
  | m + 1, [] => by simp [allLists]
  | m + 1, a :: t => by
    rw [allLists, List.mem_flatMap]
    constructor
    · rintro ⟨t', ht', hm⟩
      obtain ⟨a', ha', he⟩ := List.mem_map.1 hm
      injection he with h1 h2
      subst h1
      subst h2
      obtain ⟨hl, hall⟩ := (mem_allLists (m := m)).1 ht'
      refine ⟨by simp [hl], ?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact ha'
      · exact hall b hb'
    · rintro ⟨hl, hall⟩
      refine ⟨t, (mem_allLists (m := m)).2 ⟨by simpa using hl, fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩, ?_⟩
      exact List.mem_map.2 ⟨a, hall a List.mem_cons_self, rfl⟩

/-- The operations given by tables: symbol `s` maps `xs` to entry `code nA xs` of `tab[s]`. -/
def tabG (tab : List (List ℕ)) (nA s : ℕ) (xs : List ℕ) : ℕ := (tab.getD s []).getD (code nA xs) 0

/-- The Boolean check that the tables interpret every symbol by a polymorphism and satisfy every identity. -/
def checkTab (T : Template) (C : Cond) (tab : List (List ℕ)) : Bool :=
  (List.range C.ar.length).all (fun s => (allLists (List.range T.nA) (C.arOf s)).all
    (fun xs => decide (tabG tab T.nA s xs < T.nB))) &&
  (List.range C.ar.length).all (fun s => T.rels.all (fun R =>
    (allLists ((allLists (List.range T.nA) R.arity).filter R.memA) (C.arOf s)).all
      (fun rows => R.memB (image (tabG tab T.nA) s R.arity rows)))) &&
  C.ids.all (fun q => (allLists (List.range T.nA) q.nv).all
    (fun as => decide (tabG tab T.nA q.s (subst as q.lhs) = tabG tab T.nA q.t (subst as q.rhs))))

theorem mem_allLists_range {n r : ℕ} {xs : List ℕ} (h : ValidT n r xs) : xs ∈ allLists (List.range n) r :=
  mem_allLists.2 ⟨h.1, fun a ha => List.mem_range.2 (h.2 a ha)⟩

/-- **Existence.** Tables that pass `checkTab` solve the condition. -/
theorem solves_of_checkTab (T : Template) (C : Cond) (tab : List (List ℕ)) (h : checkTab T C tab = true) :
    Solves T C (tabG tab T.nA) := by
  simp only [checkTab, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs xs hxs => h1 s hs xs (mem_allLists_range hxs), ?_, ?_⟩
  · intro s hs R hR rows hlen hrows
    refine h2 s hs R hR rows (mem_allLists.2 ⟨hlen, fun t ht => ?_⟩)
    exact List.mem_filter.2 ⟨mem_allLists_range (hrows t ht).1, (hrows t ht).2⟩
  · intro q hq as has
    exact h3 q hq as (mem_allLists_range has)

/-- Tables that pass `checkTab` show that some interpretation of the symbols solves the condition. -/
theorem exists_solves_of_checkTab (T : Template) (C : Cond) (tab : List (List ℕ))
    (h : checkTab T C tab = true) : ∃ G, Solves T C G := ⟨_, solves_of_checkTab T C tab h⟩

theorem vals_valid {n r : ℕ} (x : Fin r → Fin n) : ValidT n r (vals x) := by
  refine ⟨vals_length x, ?_⟩
  intro v hv
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
  exact (x j).isLt

theorem subst_vals {n m nv : ℕ} (x : Fin nv → Fin n) (π : Fin m → Fin nv) :
    subst (vals x) (vals π) = vals (fun i => x (π i)) := by
  simp only [subst, vals, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  exact vals_getD x (π i)

/-- From a list-level solution of a one-symbol condition to a polymorphism on `Fin` satisfying the identities. -/
theorem exists_pol_of_solves (T : Template) {m nv : ℕ} (qs : List (Id1 m nv)) {G : ℕ → List ℕ → ℕ}
    (hG : Solves T (cond1 m nv qs) G) :
    ∃ f : (Fin m → Fin T.nA) → Fin T.nB, IsPol T f ∧ ∀ q ∈ qs, q.Holds f := by
  have h0 : 0 < (cond1 m nv qs).ar.length := by simp [cond1]
  let f : (Fin m → Fin T.nA) → Fin T.nB := fun x => ⟨G 0 (vals x), hG.range 0 h0 (vals x) (vals_valid x)⟩
  refine ⟨f, ?_, ?_⟩
  · intro R hR x hx
    let rows : List (List ℕ) := List.ofFn (fun k => vals (x k))
    have hlen : rows.length = (cond1 m nv qs).arOf 0 := by simp [rows, cond1, Cond.arOf]
    have hrows : ∀ t ∈ rows, ValidT T.nA R.arity t ∧ R.memA t = true := by
      intro t ht
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
      exact ⟨vals_valid (x k), hx k⟩
    have himg := hG.pol 0 h0 R hR rows hlen hrows
    have heq : image G 0 R.arity rows = vals (fun j => f (fun k => x k j)) := by
      apply List.ext_getElem (by simp [image, vals])
      intro j h1 h2
      have hj : j < R.arity := by simpa [image] using h1
      simp only [image, List.getElem_map, List.getElem_range, vals, List.getElem_ofFn, f]
      congr 1
      simp only [col, rows, List.map_ofFn]
      congr 1
      funext k
      simp only [Function.comp_apply]
      exact vals_getD (x k) ⟨j, hj⟩
    rw [heq] at himg
    exact himg
  · intro q hq x
    have := hG.ident q.toIdent (List.mem_map.2 ⟨q, hq, rfl⟩) (vals x) (vals_valid x)
    simp only [Id1.toIdent, subst_vals] at this
    exact Fin.ext this

/-- **Existence on `Fin` functions** from checked tables. -/
theorem exists_pol_of_checkTab (T : Template) {m nv : ℕ} (qs : List (Id1 m nv)) (tab : List (List ℕ))
    (h : checkTab T (cond1 m nv qs) tab = true) :
    ∃ f : (Fin m → Fin T.nA) → Fin T.nB, IsPol T f ∧ ∀ q ∈ qs, q.Holds f :=
  exists_pol_of_solves T qs (solves_of_checkTab T _ tab h)

/-! ## 7. Multi-symbol conditions -/

/-- The Hagemann–Mitschke chain of length `n` in height-one form (F. Starke's thesis, arXiv 2402.16729):
`p₁(x,x,x) ≈ p₁(x,y,y)`, `pᵢ(x,x,y) ≈ pᵢ₊₁(x,y,y)`, `pₙ(x,x,y) ≈ pₙ(y,y,y)`. -/
def hm (n : ℕ) : Cond :=
  ⟨List.replicate n 3, ⟨2, 0, [0, 0, 0], 0, [0, 1, 1]⟩ ::
    ((List.range (n - 1)).map (fun i => ⟨2, i, [0, 0, 1], i + 1, [0, 1, 1]⟩) ++
      [⟨2, n - 1, [0, 0, 1], n - 1, [1, 1, 1]⟩])⟩

/-- The condition `Σ(A, I)` of Barto–Bulín–Krokhin–Opršal (Sec. 3.2) for digraphs `A` (`nA` vertices, edges `EA`)
and `I` (`nI` vertices, edges `EI`): symbols `f_v` (`v < nI`) of arity `nA`, then `g_k` (one per edge of `I`) of
arity `|EA|`, with `f_u(x₀, …) ≈ g_k(x_{sources of EA})` and `f_w(x₀, …) ≈ g_k(x_{targets of EA})` for `EI[k] = (u, w)`.
`Pol(B) ⊨ Σ(A, I)` iff `I` maps to the free structure of `Pol(B)` generated by `A`. -/
def sigmaAI (nA : ℕ) (EA : List (ℕ × ℕ)) (nI : ℕ) (EI : List (ℕ × ℕ)) : Cond :=
  ⟨List.replicate nI nA ++ List.replicate EI.length EA.length,
   (List.range EI.length).flatMap (fun k =>
     [⟨nA, (EI.getD k (0, 0)).1, List.range nA, nI + k, EA.map Prod.fst⟩,
      ⟨nA, (EI.getD k (0, 0)).2, List.range nA, nI + k, EA.map Prod.snd⟩])⟩

end CspPoly
