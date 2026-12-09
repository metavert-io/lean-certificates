"""cases.py: named cases for run_case.py. Each case gives the Python template and condition (cspenc) and the
matching Lean definitions `T`, `C` and the user-facing theorem `main` (proved from `rs_valid` and `rs_unsat`).
The Python and Lean definitions of a case must agree; the kernel checks the Lean side only."""
import cspenc as E

NE_LEAN = '(fun a b => decide (a ≠ b))'
C5_LEAN = '(fun a b => decide ((a + 1) % 5 = b ∨ (b + 1) % 5 = a))'

GRAPH_POL = """  · refine (isPol_digraph_iff s).2 ?_
    intro x y hxy
    have h := hs x y (fun k => by simpa [Fin.val_inj] using hxy k)
    simpa [Fin.val_inj] using h"""


def _k3_siggers(m):
    q = E.SIGGERS4 if m == 4 else E.SIGGERS6
    T = E.digraph(3, 3, lambda a, b: a != b, lambda a, b: a != b, 'K3')
    C = E.cond1(m, 3, [(q[0], q[1])], 'siggers%d' % m)
    stmt4 = '∀ a r e : Fin 3, s ![a, r, e, a] = s ![r, a, r, e]'
    stmt6 = '∀ x y z : Fin 3, s ![x, y, x, z, y, z] = s ![y, x, z, x, z, y]'
    stmt = stmt4 if m == 4 else stmt6
    name = 'siggers4' if m == 4 else 'siggers6'
    main = """/-- No %d-ary polymorphism of `K3` satisfies Siggers' identity. -/
theorem main : ¬ ∃ s : (Fin %d → Fin 3) → Fin 3,
    (∀ x y : Fin %d → Fin 3, (∀ k, x k ≠ y k) → s x ≠ s y) ∧
    %s := by
  rintro ⟨s, hs, hsig⟩
  refine no_pol_of_unsat T (by decide) [%s] rs rs_valid rs_unsat ⟨s, ?_, ?_⟩
%s
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact (%s_holds_iff s).2 hsig""" % (m, m, m, stmt, name, GRAPH_POL, name)
    return {'T': T, 'C': C, 'ns': 'CspPoly.Examples.K3Siggers%d' % m,
            'lean_defs': 'def T : Template := digraph 3 3 %s %s\n\ndef C : Cond := cond1 %d 3 [%s]'
                         % (NE_LEAN, NE_LEAN, m, name),
            'lean_main': main}


def _olsak(nA, nB, EA, EA_lean, adj_stmt, label):
    T = E.digraph(nA, nB, EA, lambda a, b: a != b, label)
    C = E.cond1(6, 2, [(l, r) for (l, r, _) in E.OLSAK], 'olsak')
    main = """/-- No Olšák polymorphism from %s. -/
theorem main : ¬ ∃ s : (Fin 6 → Fin %d) → Fin %d,
    (∀ x y : Fin 6 → Fin %d, (∀ k, %s) → s x ≠ s y) ∧
    ∀ x y : Fin %d, s ![x, x, y, y, y, x] = s ![x, y, x, y, x, y] ∧
      s ![x, y, x, y, x, y] = s ![y, x, x, x, y, y] := by
  rintro ⟨s, hs, hol⟩
  refine no_pol_of_unsat T (by decide) olsak rs rs_valid rs_unsat ⟨s, ?_, (olsak_holds_iff s).2 hol⟩
  refine (isPol_digraph_iff s).2 ?_
  intro x y hxy
  have h := hs x y (fun k => by simpa [Fin.val_inj] using hxy k)
  simpa [Fin.val_inj] using h""" % (label, nA, nB, nA, adj_stmt, nA)
    return {'T': T, 'C': C, 'lean_main': main,
            'lean_defs': 'def T : Template := digraph %d %d %s %s\n\ndef C : Cond := cond1 6 2 olsak'
                         % (nA, nB, EA_lean, NE_LEAN)}


E2PP_LEAN = 'fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)])'
E202_LEAN = 'fun a b => decide ((a, b) ∈ [(0, 1), (1, 0), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)])'
DIG = {'C2pp': (4, [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)], E2PP_LEAN),
       'C202': (4, [(0, 1), (1, 0), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)], E202_LEAN)}


def _multi(host, C, lean_C, doc):
    n, es, el = DIG[host]
    ess = set(es)
    T = E.digraph(n, n, lambda a, b: (a, b) in ess, lambda a, b: (a, b) in ess, host)
    main = '''/-- %s -/
theorem main : ¬ ∃ G, Solves T C G := not_solves T C rs rs_valid rs_unsat''' % doc
    return {'T': T, 'C': C, 'lean_main': main,
            'lean_defs': 'def T : Template := digraph %d %d (%s) (%s)\n\ndef C : Cond := %s' % (n, n, el, el, lean_C)}


def get(name):
    if name == 'c202_sigma_c2pp_c3':
        import conditions as X
        d = _multi('C202', X.sigma_AI('C2pp', 'C3'),
                   'sigmaAI 4 [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)] 3 [(0, 1), (1, 2), (2, 0)]',
                   '`Pol(C₂^{0,2})` does not satisfy `Σ(C₂^{++}, C₃)`.')
        d['ns'] = 'CspPoly.Examples.C202NotSigmaC3'
        return d
    if name == 'c202_hm4':
        import conditions as X
        d = _multi('C202', X.named('hm', ['4']), 'hm 4',
                   'Pol(C_2^{0,2}) does not satisfy HM(4) (F. Starke, thesis Ch. 7; C_2^{0,2} is not 4-braided).')
        d['ns'] = 'CspPoly.Examples.C202NotHM4'
        return d
    if name == 'k3_siggers4':
        return _k3_siggers(4)
    if name == 'k3_siggers6':
        return _k3_siggers(6)
    if name == 'k3k5_olsak':
        d = _olsak(3, 5, lambda a, b: a != b, NE_LEAN, 'x k ≠ y k', '`K3` to `K5`')
        d['ns'] = 'CspPoly.Examples.K3K5Olsak'
        return d
    if name == 'k3k4_olsak':
        d = _olsak(3, 4, lambda a, b: a != b, NE_LEAN, 'x k ≠ y k', '`K3` to `K4`')
        d['ns'] = 'CspPoly.Examples.K3K4Olsak'
        return d
    if name == 'c5k3_olsak':
        d = _olsak(5, 3, lambda a, b: (a + 1) % 5 == b or (b + 1) % 5 == a, C5_LEAN,
                   '((x k : ℕ) + 1) % 5 = y k ∨ ((y k : ℕ) + 1) % 5 = x k', '`C5` to `K3`')
        d['ns'] = 'CspPoly.Examples.C5K3Olsak'
        return d
    raise SystemExit('unknown case ' + name)
