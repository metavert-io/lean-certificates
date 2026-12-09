#!/usr/bin/env python3
"""emit_lean.py -- turn an exact certificate JSON (from sos.py / psd.py) into a Lean 4 file checked against
PSDCert (PSDCert/Basic.lean).

Usage
  python3 emit_lean.py CERT.json -o OUT.lean [--route kernel|ring] [--name NAME] [--no-lib]
      SOS / Positivstellensatz certificate (sos.py output).
      kernel: data literals + `checkPsatzN ... = true` by `decide +kernel` + `checkPsatzN_sound` (the identity
              by normal forms); `--identity support` uses `checkPsatz` with the support list instead.
      ring:   `m*p = sum_b g_b * sum_k d_k * (sum_i L_ik z_i)^2` by `ring`, then nonnegativity by
              `positivity` (no PSDCert needed; equality multipliers are not supported on this route).
  python3 emit_lean.py CERT.json -o OUT.lean --psd --route kernel|ring [--name NAME]
      Plain PSD certificate (psd.py output): `checkLDL` (or `checkLDLPD` when every pivot is > 0) by
      `decide +kernel`, then `Matrix.PosSemidef` (`Matrix.PosDef`) of the real matrix; ring: as for theta.
  python3 emit_lean.py CERT.json -o OUT.lean --theta ADJ --route kernel|ring [--name NAME]
      Lovász theta certificate (psd.py output, M = t I - A).  ADJ is a Lean term of type
      `ℕ → ℕ → Bool` for the graph (vertices 0..n-1); t is read from y.t.
      kernel: `checkTheta n M L d t ADJ = true` by `decide +kernel`, then `theta_bound`.
      ring:   the quadratic-form identity  v^T M v = sum_k d_k (sum_i L_ik v_i)^2  by `ring`.

On the kernel route the output starts with `import PSDCert.Basic` (a module of this repository); with --no-lib it
contains only the certificate section.
The certified statement is `0 <= <expr>` with the hypotheses `0 <= g_i` for the ineqs of the spec and
`h_j = 0` for its eqs; the expression is the spec's polynomial (times the lhs multiplier, if any).
"""
import argparse
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

# The docstring of the certified inequality in the SOS / Positivstellensatz modules (both routes).
CERT_DOC = ('/-- The certified inequality: the polynomial is nonnegative at every real point that satisfies the '
            'hypotheses\n(if any). -/')

# Docstrings of a Cholesky-form certificate (no pivots, `checkCholDDZ`), by the name of the certified matrix.
FACTOR_DOC = {m: 'Its Cholesky factor `R`: `%s - R Rᵀ` is diagonally dominant (`checkCholDDZ`).' % m for m in 'MQ'}
NO_PIVOTS_DOC = 'No pivots: the empty list selects the Cholesky check (`psdOK`).'


def qraw(s):
    """A rational string as a bare Lean numeral expression."""
    return str(s).strip()


def q(s):
    """A rational string as a Lean literal of type ℚ. The ascription matters: without it, a list literal
    of a few thousand numerals leaves every `OfNat`/`Neg`/`HDiv` instance pending until the end and
    elaboration times out (measured: 5,430 numerals take 30 s of typeclass inference as bare literals in
    per-row definitions and time out at 200,000 heartbeats in one literal, but 0.9 s when ascribed)."""
    return '(%s : ℚ)' % qraw(s)


def lpoly(terms):
    return '[' + ', '.join('(%s, [%s])' % (q(c), ', '.join(str(e) for e in ex)) for c, ex in terms) + ']'


def lmat(rows):
    return '[' + ', '.join('[' + ', '.join(q(x) for x in r) + ']' for r in rows) + ']'


def trim_rows(rows):
    """Drop trailing zeros of each row: `dot3`/`dot2` stop at the shortest list, so a unit
    lower-triangular factor stored this way costs about n^3/3 multiplications instead of n^3."""
    from fractions import Fraction as F
    out = []
    for r in rows:
        r = list(r)
        while r and F(r[-1]) == 0:
            r.pop()
        out.append(r)
    return out


def lvec(v):
    return '[' + ', '.join(q(x) for x in v) + ']'


def lexps(es):
    return '[' + ', '.join('[' + ', '.join(str(e) for e in ex) + ']' for ex in es) + ']'


def expr(s):
    """A sympy-style polynomial string as Lean syntax."""
    s = s.replace('**', '^')
    if '"' in s or '#' in s:
        raise SystemExit('bad expression')
    return s


def mono_str(ex, vs):
    parts = []
    for v, e in zip(vs, ex):
        if e == 1:
            parts.append(v)
        elif e > 1:
            # typed exponent: an untyped `x ^ 14` waits for default instances, and a statement with
            # ~100 such terms times out at 200,000 heartbeats (typed: 0.1 s for 119 terms)
            parts.append('%s ^ (%d : ℕ)' % (v, e))
    return ' * '.join(parts) if parts else '1'


def poly_str(terms, vs):
    out = []
    for c, ex in terms:
        m = mono_str(ex, vs)
        out.append('(%s : ℝ)' % qraw(c) if m == '1' else '(%s : ℝ) * %s' % (qraw(c), m))
    return ' + '.join(out) if out else '0'


def check_banned(text):
    bad = ['sorry', 'admit', 'native_decide', 'axiom', '"', 'attribute', 'macro', 'syntax', 'notation',
           'opaque']
    for b in bad:
        if re.search(r'(?<![A-Za-z_])' + re.escape(b) + r'(?![A-Za-z_])', text) if b != '"' else b in text:
            raise SystemExit('banned token in output: ' + b)
    if re.search(r'^\s*#[A-Za-z]', text, re.M):
        raise SystemExit('banned # command in output')


def spec_of(cert):
    return cert.get('meta', {}).get('spec', {})


def target_expr(cert):
    """The statement's polynomial: the spec's own string when it is short, otherwise the exact terms with
    typed numerals (long untyped polynomial strings time out in elaboration: every numeral stays pending)."""
    sp = spec_of(cert)
    vs = cert['vars']
    if len(sp.get('p', '')) <= 300 and len(sp.get('lhs_multiplier', '') or '') <= 300:
        p = '(' + expr(sp['p']) + ')'
        if sp.get('lhs_multiplier'):
            p = '(' + expr(sp['lhs_multiplier']) + ') * ' + p
        return p
    if cert.get('lhs_multiplier'):
        return '(' + poly_str(cert['lhs_multiplier'], vs) + ') * (' + poly_str(cert['p_orig'], vs) + ')'
    return '(' + poly_str(cert['p'], vs) + ')'


def hyps(cert):
    sp = spec_of(cert)
    hs = []
    for i, g in enumerate(sp.get('ineqs', [])):
        hs.append('(hg%d : 0 ≤ %s)' % (i, expr(g)))
    for j, h in enumerate(sp.get('eqs', [])):
        hs.append('(hh%d : %s = 0)' % (j, expr(h)))
    return hs


def emit_sos_kernel(cert, name, identity='normal'):
    vs = cert['vars']
    X = '(fun i => [%s].getD i 0)' % ', '.join(vs)
    blocks = []
    for b in cert['blocks']:
        blocks.append('⟨%s,\n    %s,\n    %s,\n    %s,\n    %s⟩' % (
            lpoly(b['g']), lexps(b['z']), lmat(b['Q']), lmat(trim_rows(b['L'])), lvec(b['d'])))
    eqs = ['(%s, %s)' % (lpoly(e['lam']), lpoly(e['h'])) for e in cert['eqs']]
    nb = len(cert['blocks'])
    out = []
    out.append('namespace %s\n\nopen PSDCert\n' % name)
    out.append('set_option maxRecDepth 100000 in\n/-- The certified polynomial. -/\ndef cP : Poly := %s\n' % lpoly(cert['p']))
    out.append('set_option maxRecDepth 100000 in\n/-- The blocks `g, z, Q, L, d`. -/\ndef cBlocks : List Block := [%s]\n' % ',\n  '.join(blocks))
    out.append('set_option maxRecDepth 100000 in\n/-- The equality multipliers `(λ, h)`. -/\ndef cEqs : List (Poly × Poly) := [%s]\n' % ', '.join(eqs))
    if identity == 'support':
        out.append('/-- The support. -/\ndef cS : List (List ℕ) := %s\n' % lexps(cert['support']))
        out.append('theorem cert_ok : checkPsatz cP cBlocks cEqs cS = true := by decide +kernel\n')
    else:
        out.append('theorem cert_ok : checkPsatzN cP cBlocks cEqs = true := by decide +kernel\n')
    sig = ' '.join(['(%s : ℝ)' % ' '.join(vs)] + hyps(cert))
    alts = ' | '.join(['rfl'] * nb)
    out.append(CERT_DOC)
    out.append('theorem cert_nonneg %s :\n    0 ≤ %s := by' % (sig, target_expr(cert)))
    out.append('  have key := %s cert_ok %s ?_ ?_' % ('checkPsatz_sound' if identity == 'support' else 'checkPsatzN_sound', X))
    out.append('  · have e : peval %s cP = %s := by' % (X, target_expr(cert)))
    out.append('      simp [peval, mono, monoAt, cP]')
    out.append('      ring')
    out.append('    rwa [e] at key')
    out.append('  · intro bl hb')
    out.append('    simp only [cBlocks, List.mem_cons, List.mem_nil_iff, or_false] at hb')
    out.append('    rcases hb with %s <;> simp [peval, mono, monoAt] <;> positivity' % alts)
    out.append('  · intro m hm')
    if cert['eqs']:
        ne = len(cert['eqs'])
        out.append('    simp only [cEqs, List.mem_cons, List.mem_nil_iff, or_false] at hm')
        out.append('    rcases hm with %s <;> simp [peval, mono, monoAt] <;> linarith' % ' | '.join(['rfl'] * ne))
    else:
        out.append('    simp [cEqs] at hm')
    out.append('\nend %s\n' % name)
    return '\n'.join(out)


def emit_sos_ring(cert, name):
    if cert['eqs']:
        raise SystemExit('ring route: equality multipliers not supported')
    vs = cert['vars']
    from fractions import Fraction as F
    sp = spec_of(cert)
    ineqs = sp.get('ineqs', [])
    rhs_parts = []
    for b in cert['blocks']:
        z, L, d = b['z'], b['L'], b['d']
        N = len(z)
        sq = []
        for k in range(N):
            if F(d[k]) == 0:
                continue
            lin = []
            for i in range(N):
                if F(L[i][k]) != 0:
                    lin.append('(%s : ℝ) * %s' % (qraw(L[i][k]), mono_str(z[i], vs)))
            sq.append('(%s : ℝ) * (%s) ^ (2 : ℕ)' % (qraw(d[k]), ' + '.join(lin)))
        if not sq:
            continue
        sigma = ' + '.join(sq)
        g = b['g']
        if len(g) == 1 and F(g[0][0]) == 1 and all(e == 0 for e in g[0][1]):
            rhs_parts.append('(%s)' % sigma)
        else:
            rhs_parts.append('(%s) * (%s)' % (poly_str(g, vs), sigma))
    rhs = ' +\n      '.join(rhs_parts)
    sig = ' '.join(['(%s : ℝ)' % ' '.join(vs)] + hyps(cert))
    out = []
    out.append('namespace %s\n' % name)
    out.append('set_option maxRecDepth 100000 in')
    out.append(CERT_DOC)
    out.append('theorem cert_nonneg %s :\n    0 ≤ %s := by' % (sig, target_expr(cert)))
    out.append('  have key : %s =\n      %s := by\n    ring' % (target_expr(cert), rhs))
    out.append('  rw [key]')
    out.append('  positivity')
    out.append('\nend %s\n' % name)
    del ineqs
    return '\n'.join(out)


def emit_theta_kernel(cert, name, adj):
    n = len(cert['Q'])
    t = cert['y']['t']
    out = []
    out.append('namespace %s\n\nopen PSDCert\n' % name)
    out.append('/-- The graph. -/\ndef adj : ℕ → ℕ → Bool := %s\n' % adj)
    out.append('set_option maxRecDepth 100000 in\n/-- `M = t I - A`. -/\ndef cM : List (List ℚ) := %s\n' % lmat(cert['Q']))
    out.append('set_option maxRecDepth 100000 in\n/-- %s -/\ndef cL : List (List ℚ) := %s\n'
               % (FACTOR_DOC['M'] if not cert['d'] else 'Its LDLᵀ factor.', lmat(trim_rows(cert['L']))))
    out.append('set_option maxRecDepth 100000 in\n/-- %s -/\ndef cD : List ℚ := %s\n'
               % (NO_PIVOTS_DOC if not cert['d'] else 'Its pivots.', lvec(cert['d'])))
    out.append('theorem cert_ok : checkTheta %d cM cL cD (%s) adj = true := by decide +kernel\n' % (n, q(t)))
    out.append('/-- Every independent set has at most `t` vertices. -/')
    out.append('theorem indep_card_le (S : Finset ℕ) (hS : ∀ a ∈ S, a < %d)\n'
               '    (hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = false) : (S.card : ℚ) ≤ %s :=\n'
               '  theta_bound cert_ok S hS hind\n' % (n, q(t)))
    out.append('end %s\n' % name)
    return '\n'.join(out)


def emit_psd_kernel(cert, name):
    from fractions import Fraction as F
    n = len(cert['Q'])
    pd = len(cert['d']) == n and all(F(x) > 0 for x in cert['d'])
    out = []
    out.append('namespace %s\n\nopen PSDCert\n' % name)
    out.append('set_option maxRecDepth 100000 in\n/-- The matrix. -/\ndef cQ : List (List ℚ) := %s\n' % lmat(cert['Q']))
    out.append('set_option maxRecDepth 100000 in\n/-- %s -/\ndef cL : List (List ℚ) := %s\n'
               % (FACTOR_DOC['Q'] if not cert['d'] else 'Its LDLᵀ factor.', lmat(trim_rows(cert['L']))))
    if cert['d']:
        out.append('set_option maxRecDepth 100000 in\n/-- Its pivots. -/\ndef cD : List ℚ := %s\n' % lvec(cert['d']))
    if not cert['d']:
        out.append('theorem cert_ok : checkCholDDZ %d cQ cL = true := by decide +kernel\n' % n)
        out.append('theorem cert_posSemidef : (toMat %d cQ).PosSemidef := posSemidef_of_checkCholDDZ cert_ok\n' % n)
    elif pd:
        out.append('theorem cert_ok : checkLDLPD %d cQ cL cD = true := by decide +kernel\n' % n)
        out.append('theorem cert_posDef : (toMat %d cQ).PosDef := posDef_of_checkLDLPD cert_ok\n' % n)
    else:
        out.append('theorem cert_ok : checkLDL %d cQ cL cD = true := by decide +kernel\n' % n)
        out.append('theorem cert_posSemidef : (toMat %d cQ).PosSemidef := posSemidef_of_checkLDL cert_ok\n' % n)
    out.append('end %s\n' % name)
    return '\n'.join(out)


def emit_theta_ring(cert, name):
    from fractions import Fraction as F
    M, L, d = cert['Q'], cert['L'], cert['d']
    n = len(M)
    vs = ['v%d' % i for i in range(n)]
    lhs = []
    for i in range(n):
        for j in range(n):
            if F(M[i][j]) != 0:
                lhs.append('%s * (%s : ℝ) * %s' % (vs[i], qraw(M[i][j]), vs[j]))
    sq = []
    for k in range(n):
        if F(d[k]) == 0:
            continue
        lin = ['(%s : ℝ) * %s' % (qraw(L[i][k]), vs[i]) for i in range(n) if F(L[i][k]) != 0]
        sq.append('(%s : ℝ) * (%s) ^ (2 : ℕ)' % (qraw(d[k]), ' + '.join(lin)))
    out = []
    out.append('namespace %s\n' % name)
    out.append('set_option maxRecDepth 100000 in')
    out.append('theorem quad_nonneg (%s : ℝ) :\n    0 ≤ %s := by' % (' '.join(vs), ' + '.join(lhs)))
    out.append('  have key : %s =\n      %s := by\n    ring' % (' + '.join(lhs), ' +\n      '.join(sq)))
    out.append('  rw [key]')
    out.append('  positivity')
    out.append('\nend %s\n' % name)
    return '\n'.join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('-o', '--out', required=True)
    ap.add_argument('--route', default='kernel', choices=['kernel', 'ring'])
    ap.add_argument('--name', default=None)
    ap.add_argument('--theta', default=None, help='Lean adjacency term (theta mode)')
    ap.add_argument('--psd', action='store_true', help='plain PSD certificate (psd.py output)')
    ap.add_argument('--no-lib', action='store_true', help='only the certificate section')
    ap.add_argument('--epilogue', default=None, help='Lean file appended after the certificate section')
    ap.add_argument('--identity', default='normal', choices=['normal', 'support'],
                    help='polynomial identity by normal forms (checkPsatzN, default) or by the support list (checkPsatz)')
    a = ap.parse_args()
    cert = json.load(open(a.cert))
    name = a.name or re.sub(r'[^A-Za-z0-9]', '_', os.path.basename(a.cert).split('.')[0]).capitalize()
    if a.psd:
        body = emit_psd_kernel(cert, name) if a.route == 'kernel' else emit_theta_ring(cert, name)
    elif a.theta:
        body = emit_theta_kernel(cert, name, a.theta) if a.route == 'kernel' else emit_theta_ring(cert, name)
    else:
        body = emit_sos_kernel(cert, name, a.identity) if a.route == 'kernel' else emit_sos_ring(cert, name)
    if a.no_lib:
        text = body
    elif a.route == 'ring':
        text = 'import Mathlib\n\n' + body
    else:
        text = 'import PSDCert.Basic\n\n' + body
    if a.epilogue:
        text += '\n' + open(a.epilogue).read()
    check_banned(text)
    with open(a.out, 'w') as f:
        f.write(text)
    print('wrote %s (%d lines, %d bytes)' % (a.out, text.count('\n'), len(text)))


if __name__ == '__main__':
    main()
