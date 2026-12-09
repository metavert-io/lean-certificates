#!/usr/bin/env python3
"""pep_gd.py: exact PEP certificate for gradient descent on convex L-smooth functions.

Problem (Drori-Teboulle 2014; Taylor-Hendrickx-Glineur interpolation).
  x_{k+1} = x_k - (1/L) g_k, g_k = grad f(x_k), k = 0..N-1.
  Claim: f(x_N) - f* <= L ||x_0 - x*||^2 / (4N+2).
Points I = {*, 0, ..., N} with g_* = 0, f_* = f*. Interpolation inequality for (i, j):
  Q_ij = f_i - f_j - <g_j, x_i - x_j> - ||g_i - g_j||^2 / (2L) >= 0.
Certificate (tau, lambda_ij >= 0, S PSD) with the identity, holding for all vectors and reals,
  tau ||x_0 - x*||^2 - (f_N - f_*) - sum_ij lambda_ij Q_ij = sum_ab S_ab <u_a, u_b>,
  u = (x_0 - x*, g_0, ..., g_N).
The f-coefficients cancel exactly when lambda is a unit flow from N to * (checked below).

Everything is computed for L = 1. General L by scaling: lambda is unchanged, tau_L = L tau_1 and,
in the basis v = (x_0 - x*, g_0/L, ..., g_N/L), S_L = L S_1 (so S_L = L * D S_1 D in the basis u,
D = diag(1, 1/L, ..., 1/L)). Proof: put y = L x, F = L f; then (y, g, F) is an L = 1 instance.
The script checks the general-L identity symbolically (sympy, L a symbol) as well.

lambda comes from the closed form (Drori-Teboulle, h = 1):
  pair (k-1, k), k = 1..N:   lambda = k / (2N+1-k)
  pair (*, k):               t_0 = lambda_(0,1), t_k = lambda_(k,k+1) - lambda_(k-1,k), t_N = 1 - lambda_(N-1,N)
  every other pair:          0
The dual SDP over all (N+2)(N+1) ordered pairs is also solved numerically (cvxpy + CLARABEL) to
confirm tau* = 1/(4N+2), and the numerical lambda is rationalized with limit_denominator as a
second, independent route (reported, not used for the JSON when the closed form verifies).

PSD is verified by exact LDL^T over Fractions: S = Lf diag(d) Lf^T, Lf unit lower-triangular,
d >= 0, and a zero pivot only when the rest of its column is already zero. Then
  u^T S u = sum_k d_k ||w_k||^2,  w_k = sum_{j >= k} Lf[j][k] u_j.

Usage (needs numpy, sympy and, for the numerical check, cvxpy):
  python3 pep_gd.py                 N = 1 2 3 5, writes gd_N{N}.json next to this file
  python3 pep_gd.py 2 3 --no-sdp    chosen N, skip the numerical SDP
  python3 pep_gd.py 4 --print       also print S, Lf and d
  python3 pep_gd.py 2 3 --lean F    write the standalone Lean 4 proof of the N = 2, 3 cases to F
"""
import argparse
import json
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
STAR = 's'  # label of the optimum x* in pair names


# ---------------------------------------------------------------- problem data (L = 1)

def points(N):
    return [STAR] + list(range(N + 1))


def pairs(N):
    P = points(N)
    return [(i, j) for i in P for j in P if i != j]


def bx(N, i):
    """Coefficients of x_i - x* in u = (x_0 - x*, g_0, ..., g_N), L = 1: x_k = x_0 - sum_{m<k} g_m."""
    v = [Fr(0)] * (N + 2)
    if i == STAR:
        return v
    v[0] = Fr(1)
    for m in range(i):
        v[1 + m] = Fr(-1)
    return v


def bg(N, i):
    v = [Fr(0)] * (N + 2)
    if i != STAR:
        v[1 + i] = Fr(1)
    return v


def gram_matrix(N, tau, lam):
    """S with u^T S u = tau ||x_0-x*||^2 + sum lam_ij (<g_j, x_i - x_j> + ||g_i - g_j||^2 / 2)."""
    n = N + 2
    S = [[Fr(0)] * n for _ in range(n)]
    S[0][0] += tau
    for (i, j), l in lam.items():
        if l == 0:
            continue
        gj = bg(N, j)
        dx = [a - b for a, b in zip(bx(N, i), bx(N, j))]
        dg = [a - b for a, b in zip(bg(N, i), bg(N, j))]
        for a in range(n):
            for b in range(n):
                S[a][b] += l * ((gj[a] * dx[b] + dx[a] * gj[b]) / 2 + dg[a] * dg[b] / 2)
    return S


def f_coefficients(N, lam):
    """Coefficient of each f_k in -(f_N - f_*) - sum lam_ij (f_i - f_j); all must be 0."""
    c = {p: Fr(0) for p in points(N)}
    c[N] -= 1
    c[STAR] += 1
    for (i, j), l in lam.items():
        c[i] -= l
        c[j] += l
    return c


def closed_form(N):
    """Drori-Teboulle multipliers for the step 1/L; tau = 1/(4N+2)."""
    lam = {p: Fr(0) for p in pairs(N)}
    chain = {k: Fr(k, 2 * N + 1 - k) for k in range(1, N + 1)}  # pair (k-1, k)
    for k in range(1, N + 1):
        lam[(k - 1, k)] = chain[k]
    lam[(STAR, 0)] = chain[1]
    for k in range(1, N):
        lam[(STAR, k)] = chain[k + 1] - chain[k]
    lam[(STAR, N)] = 1 - chain[N]
    return Fr(1, 4 * N + 2), lam


# ---------------------------------------------------------------- exact LDL^T

def ldlt(S):
    """Exact LDL^T. Returns (Lf, d) or raises ValueError. Zero pivot only with a zero rest-column."""
    n = len(S)
    A = [row[:] for row in S]
    Lf = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    d = [Fr(0)] * n
    for k in range(n):
        p = A[k][k]
        if p < 0:
            raise ValueError('negative pivot %s at %d' % (p, k))
        d[k] = p
        if p == 0:
            bad = [i for i in range(k + 1, n) if A[i][k] != 0]
            if bad:
                raise ValueError('zero pivot at %d with nonzero column entries at %s' % (k, bad))
            continue
        for i in range(k + 1, n):
            Lf[i][k] = A[i][k] / p
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] -= A[i][k] * A[k][j] / p
    return Lf, d


def check_ldlt(S, Lf, d):
    n = len(S)
    for i in range(n):
        if Lf[i][i] != 1 or any(Lf[i][j] != 0 for j in range(i + 1, n)):
            return False
    for i in range(n):
        for j in range(n):
            if sum(Lf[i][k] * d[k] * Lf[j][k] for k in range(n)) != S[i][j]:
                return False
    return all(x >= 0 for x in d)


# ---------------------------------------------------------------- independent identity checks

def random_identity_check(N, tau, lam, Lf, d, trials=5, seed=1):
    """Evaluate both sides at random rational points (vectors in Q^(N+2), random f) with L = 1,
    straight from the definitions of x_k, Q_ij and w_k (no use of the matrix S)."""
    rnd = random.Random(seed)
    dim = N + 2
    n = N + 2

    def rv():
        return [Fr(rnd.randint(-9, 9), rnd.randint(1, 5)) for _ in range(dim)]

    def ip(a, b):
        return sum(p * q for p, q in zip(a, b))

    def sub(a, b):
        return [p - q for p, q in zip(a, b)]

    for _ in range(trials):
        xs, x0 = rv(), rv()
        g = {k: rv() for k in range(N + 1)}
        g[STAR] = [Fr(0)] * dim
        f = {p: Fr(rnd.randint(-20, 20), rnd.randint(1, 7)) for p in points(N)}
        x = {STAR: xs, 0: x0}
        for k in range(N):
            x[k + 1] = sub(x[k], g[k])
        r = sub(x0, xs)
        lhs = tau * ip(r, r) - (f[N] - f[STAR])
        for (i, j), l in lam.items():
            if l:
                Q = f[i] - f[j] - ip(g[j], sub(x[i], x[j])) - ip(sub(g[i], g[j]), sub(g[i], g[j])) / 2
                lhs -= l * Q
        u = [r] + [g[k] for k in range(N + 1)]
        rhs = Fr(0)
        for k in range(n):
            w = [sum(Lf[j][k] * u[j][c] for j in range(n)) for c in range(dim)]
            rhs += d[k] * ip(w, w)
        if lhs != rhs:
            return False
    return True


def symbolic_general_L_check(N, tau1, lam, Lf, d):
    """sympy: with L a symbol and the Gram entries of (x*, x_0, g_0..g_N) as free symbols,
    L tau1 ||x0-x*||^2 - (f_N - f_*) - sum lam Q_ij(L) - sum_k d_k L ||w_k(x0-x*, g/L)||^2 == 0."""
    import sympy as sp
    Ls = sp.Symbol('L', positive=True)
    names = ['xs', 'x0'] + ['g%d' % k for k in range(N + 1)]
    m = len(names)
    G = [[None] * m for _ in range(m)]
    for a in range(m):
        for b in range(a, m):
            G[a][b] = G[b][a] = sp.Symbol('G_%s_%s' % (names[a], names[b]))
    fsym = {p: sp.Symbol('f_%s' % p) for p in points(N)}

    def vec(coeffs):  # dict name -> sympy coefficient
        return coeffs

    def ip(a, b):
        return sp.expand(sum(ca * cb * G[names.index(na)][names.index(nb)]
                             for na, ca in a.items() for nb, cb in b.items()))

    def lin(*terms):
        out = {}
        for c, v in terms:
            for k2, val in v.items():
                out[k2] = out.get(k2, 0) + c * val
        return out

    X = {STAR: {'xs': 1}, 0: {'x0': 1}}
    Gv = {STAR: {}}
    for k in range(N + 1):
        Gv[k] = {'g%d' % k: 1}
    for k in range(N):
        X[k + 1] = lin((1, X[k]), (-1 / Ls, Gv[k]))
    r = lin((1, X[0]), (-1, X[STAR]))
    expr = Ls * sp.Rational(tau1.numerator, tau1.denominator) * ip(r, r) - (fsym[N] - fsym[STAR])
    for (i, j), l in lam.items():
        if l:
            dg = lin((1, Gv[i]), (-1, Gv[j]))
            Q = fsym[i] - fsym[j] - ip(Gv[j], lin((1, X[i]), (-1, X[j]))) - ip(dg, dg) / (2 * Ls)
            expr -= sp.Rational(l.numerator, l.denominator) * Q
    u = [r] + [lin((1 / Ls, Gv[k])) for k in range(N + 1)]
    n = N + 2
    for k in range(n):
        if d[k] == 0:
            continue
        w = lin(*[(sp.Rational(Lf[j][k].numerator, Lf[j][k].denominator), u[j]) for j in range(n)])
        expr -= sp.Rational(d[k].numerator, d[k].denominator) * Ls * ip(w, w)
    return sp.simplify(sp.expand(expr)) == 0


# ---------------------------------------------------------------- numerical dual SDP

def chain_star_pairs(N):
    return [(k - 1, k) for k in range(1, N + 1)] + [(STAR, k) for k in range(N + 1)]


def solve_sdp(N, support=None, verbose=False):
    """min tau s.t. S(tau, lam) PSD, lam >= 0 a unit flow N -> *; support = allowed pairs (all if None)."""
    import cvxpy as cp
    import numpy as np
    P = support if support is not None else pairs(N)
    n = N + 2
    lam = cp.Variable(len(P), nonneg=True)
    tau = cp.Variable()
    # S(tau, lam) is affine; build it from the exact unit matrices.
    S = tau * np.outer(np.eye(n)[0], np.eye(n)[0])
    for idx, p in enumerate(P):
        M = gram_matrix(N, Fr(0), {p: Fr(1)})
        S = S + lam[idx] * np.array([[float(v) for v in row] for row in M])
    cons = [(S + S.T) / 2 >> 0]
    for pt in points(N):
        e = 0
        for idx, (i, j) in enumerate(P):
            if i == pt:
                e = e - lam[idx]
            if j == pt:
                e = e + lam[idx]
        # f_coefficients(pt) = e + [pt == *] - [pt == N] must vanish
        target = (1 if pt == N else 0) - (1 if pt == STAR else 0)
        cons.append(e == target)
    prob = cp.Problem(cp.Minimize(tau), cons)
    prob.solve(solver=cp.CLARABEL, verbose=verbose)
    lam_full = {p: 0.0 for p in pairs(N)}
    lam_full.update({p: float(lam.value[idx]) for idx, p in enumerate(P)})
    return prob.status, float(tau.value), lam_full


def rationalize(N, tau_num, lam_num, den=1000):
    """Round lam to small denominators, drop tiny ones, restore the flow on the (*, k) pairs,
    take tau = 1/(4N+2); return (tau, lam) or None if the flow repair fails."""
    lam = {p: Fr(v).limit_denominator(den) if v > 1e-7 else Fr(0) for p, v in lam_num.items()}
    c = f_coefficients(N, lam)
    # repair: put the residual at each iterate k on the pair (*, k) (adds c[k] to f_k's balance)
    for k in range(N + 1):
        if c[k] != 0:
            lam[(STAR, k)] += c[k]
            if lam[(STAR, k)] < 0:
                return None
    if any(v != 0 for v in f_coefficients(N, lam).values()):
        return None
    return Fr(1, 4 * N + 2), lam


# ---------------------------------------------------------------- Lean 4 emitter

WORDS = {1: 'one', 2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six'}

LEAN_HEADER = """import Mathlib

/-!
Gradient descent with step 1/L on a convex L-smooth function:
  f(x_N) - f* <= L ||x0 - x*||^2 / (4N+2)   (Drori-Teboulle 2014),
proved from an exact rational performance-estimation certificate.

Points *, 0, ..., N with g_* = 0. Interpolation inequality for the ordered pair (i, j):
  f_i >= f_j + <g_j, x_i - x_j> + ||g_i - g_j||^2 / (2L).
Only the pairs (k-1, k) and (*, k) carry a nonzero multiplier, so only those are assumed; for (*, k)
the last term is ||g_k||^2 / (2L). Every convex L-smooth f satisfies all of them.
Certificate (L = 1), with u = (x0 - x*, g0, ..., gN):
  tau ||x0 - x*||^2 - (f_N - f_*) - sum lambda_ij Q_ij = sum_k d_k ||w_k||^2,
tau = 1/(4N+2), lambda on the pairs (k-1, k) equal to k/(2N+1-k), lambda on (*, k) the flow balance,
w_k and d_k the columns of an exact LDL^T factorisation of the Gram matrix S (rank N+1).
General L: put y = L x and F = L f, which is an L = 1 instance.
Generated by tools/sos/examples/pep/pep_gd.py (the certificate in gd_N2.json and gd_N3.json).
-/

namespace PepGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An interpolation inequality multiplied by L, in the scaled variables L x and L f
(q is the squared gradient difference, ‖g_i - g_j‖ ^ 2, or ‖g_j‖ ^ 2 when g_i = g_* = 0). -/
theorem interp_scale {L : ℝ} (hL : 0 < L) {fi fj q : ℝ} {xi xj gj : E}
    (h : fi ≥ fj + inner ℝ gj (xi - xj) + 1 / (2 * L) * q) :
    L * fi ≥ L * fj + inner ℝ gj (L • xi - L • xj) + 1 / 2 * q := by
  have hL' : L ≠ 0 := hL.ne'
  have hc : L * (1 / (2 * L)) = 1 / 2 := by field_simp
  have e : inner ℝ gj (L • xi - L • xj) = L * inner ℝ gj (xi - xj) := by
    rw [← smul_sub, real_inner_smul_right]
  have h' := mul_le_mul_of_nonneg_left h hL.le
  have e2 : L * (fj + inner ℝ gj (xi - xj) + 1 / (2 * L) * q)
      = L * fj + L * inner ℝ gj (xi - xj) + L * (1 / (2 * L)) * q := by ring
  rw [e2, hc] at h'
  rw [e]
  linarith

/-- A gradient step in the scaled variables: L x_(k+1) = L x_k - g_k. -/
theorem step_scale {L : ℝ} (hL : 0 < L) {x y g : E} (h : y = x - (1 / L) • g) :
    L • y = L • x - g := by
  rw [h, smul_sub, smul_smul, mul_one_div_cancel hL.ne', one_smul]

/-- Undo the scaling in the conclusion. -/
theorem final_scale {L a b c : ℝ} (hL : 0 < L) {x y : E}
    (h : L * a - L * b ≤ ‖L • x - L • y‖ ^ 2 / c) : a - b ≤ L * ‖x - y‖ ^ 2 / c := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hL] at h
  have h' : L * (a - b) ≤ L * (L * ‖x - y‖ ^ 2 / c) := by
    have e1 : L * (a - b) = L * a - L * b := by ring
    have e2 : L * (L * ‖x - y‖ ^ 2 / c) = (L * ‖x - y‖) ^ 2 / c := by ring
    rw [e1, e2]
    exact h
  exact le_of_mul_le_mul_left h' hL
"""

def lean_rat(q):
    q = Fr(q)
    return '(%d : ℝ)' % q.numerator if q.denominator == 1 else '(%d / %d : ℝ)' % (q.numerator, q.denominator)


def pack(head, chunks, indent, width=100):
    """Greedy line packing of space-separated chunks after head; continuation lines get indent."""
    lines, cur = [], head
    for c in chunks:
        if len(cur) + 1 + len(c) > width and cur.strip():
            lines.append(cur)
            cur = ' ' * indent + c
        else:
            cur = cur + ' ' + c
    lines.append(cur)
    return '\n'.join(lines)


def doc(text, indent=0):
    import textwrap
    return textwrap.fill('/-- %s -/' % text, width=100, subsequent_indent=' ' * (indent + 4))


def lean_theorems(N, tau, lam, Lf, d, tactic='linear_combination'):
    """Unit lemma (L = 1, variables y, F) and the main theorem for general L.
    tactic: linear_combination (the exact lambda and d as coefficients, after putting every inner
    product of two base vectors in one order) or linarith (lets linarith find the coefficients)."""
    w = WORDS.get(N, str(N))
    n = N + 2
    nm = lambda p: 's' if p == STAR else str(p)
    used = [(i, j) for (i, j), v in lam.items() if v != 0]

    def hyp(i, j, X, Fv, half):
        sq = '‖g%s‖' % nm(j) if i == STAR else '‖g%s - g%s‖' % (nm(i), nm(j))
        return '%s%s ≥ %s%s + inner ℝ g%s (%s%s - %s%s) + %s * %s ^ 2' % (
            Fv, nm(i), Fv, nm(j), nm(j), X, nm(i), X, nm(j), half, sq)

    pts = ['s'] + [str(k) for k in range(N + 1)]
    vecs = lambda X: ' '.join('%s%s' % (X, p) for p in pts)
    gnames = ' '.join('g%d' % k for k in range(N + 1))
    out = []
    # ---- unit lemma
    lam_txt = ', '.join('(%s,%s) %s' % ('*' if i == STAR else i, '*' if j == STAR else j, lam[(i, j)])
                        for (i, j) in used)
    out.append(doc('Unit case of N = %d (L = 1, in y = L x and F = L f), tau = %s. Multipliers: %s.'
                   % (N, tau, lam_txt)))
    sig = ['(%s %s : E)' % (vecs('y'), gnames), '(%s : ℝ)' % vecs('F')]
    sig += ['(h%d : y%d = y%d - g%d)' % (k + 1, k + 1, k, k) for k in range(N)]
    out.append(pack('theorem gd_unit_%s' % w, sig, 4))
    for (i, j) in used:
        out.append('    (h%s%s : %s)' % (nm(i), nm(j), hyp(i, j, 'y', 'F', '1 / 2')))
    out[-1] += ' :'
    out.append('    F%d - Fs ≤ ‖y0 - ys‖ ^ 2 / %d := by' % (N, 4 * N + 2))
    out.append('  subst ' + ' '.join('h%d' % (k + 1) for k in range(N)))
    basis = ['y0 - ys'] + ['g%d' % k for k in range(N + 1)]
    out.append('  -- PSD part: S = sum_k d_k w_k w_k^T (exact LDL^T), d = %s' % ', '.join(str(x) for x in d))
    plus = False
    for k in range(n):
        if d[k] == 0:
            continue
        toks = [basis[k]]
        for j in range(k + 1, n):
            c = Lf[j][k]
            if c == 0:
                continue
            toks[-1] += ' -' if c < 0 else ' +'
            plus = plus or c > 0
            toks.append(basis[j] if abs(c) == 1 else '%s • %s' % (lean_rat(abs(c)), basis[j]))
        toks[0] = '‖' + toks[0]
        toks[-1] += '‖ ^ 2 := sq_nonneg _'
        out.append(pack('  have w%d : 0 ≤' % k, toks, 6))
    simps = ['← real_inner_self_eq_norm_sq', 'inner_sub_left', 'inner_sub_right']
    if plus:
        simps += ['inner_add_left', 'inner_add_right']
    simps += ['real_inner_smul_left', 'real_inner_smul_right']
    toks = [x + ',' for x in simps]
    toks[0] = '[' + toks[0]
    toks[-1] = toks[-1][:-1] + '] at *'
    out.append(pack('  simp only', toks, 4))
    names = ['ys', 'y0'] + ['g%d' % k for k in range(N + 1)]
    toks = ['real_inner_comm %s %s,' % (names[a], names[b]) for a in range(len(names))
            for b in range(a + 1, len(names))]
    toks[0] = '[' + toks[0]
    if tactic == 'linarith':
        toks[-1] = toks[-1][:-1] + ']'
        out.append(pack('  linarith', toks, 4))
    else:
        toks[-1] = toks[-1][:-1] + '] at *'
        out.append('  -- one order for each inner product of two base vectors')
        out.append(pack('  simp only', toks, 4))
        out.append('  -- the certificate: lambda_ij for the pairs, d_k for the squares')
        comb = ['%s * h%s%s' % (lean_rat(lam[(i, j)]), nm(i), nm(j)) for (i, j) in used]
        comb += ['%s * w%d' % (lean_rat(d[k]), k) for k in range(n) if d[k] != 0]
        toks = [c + ' +' for c in comb]
        toks[-1] = toks[-1][:-2]
        out.append(pack('  linear_combination', toks, 4))
    out.append('')
    # ---- main theorem
    out.append(doc('N = %d: f(x%d) - f* <= L ||x0 - x*||^2 / %d, from the %d interpolation inequalities '
                   'the certificate uses.' % (N, N, 4 * N + 2, len(used))))
    sig = ['(L : ℝ)', '(hL : 0 < L)', '(%s %s : E)' % (vecs('x'), gnames), '(%s : ℝ)' % vecs('f')]
    sig += ['(h%d : x%d = x%d - (1 / L) • g%d)' % (k + 1, k + 1, k, k) for k in range(N)]
    out.append(pack('theorem gd_rate_%s' % w, sig, 4))
    for (i, j) in used:
        out.append('    (h%s%s : %s)' % (nm(i), nm(j), hyp(i, j, 'x', 'f', '1 / (2 * L)')))
    out[-1] += ' :'
    out.append('    f%d - fs ≤ L * ‖x0 - xs‖ ^ 2 / %d := by' % (N, 4 * N + 2))
    toks = ['(L • x%s)' % p for p in pts] + gnames.split() + ['(L * f%s)' % p for p in pts]
    toks += ['(step_scale hL h%d)' % (k + 1) for k in range(N)]
    toks += ['(interp_scale hL h%s%s)' % (nm(i), nm(j)) for (i, j) in used]
    out.append(pack('  have H := gd_unit_%s' % w, toks, 4))
    out.append('  exact final_scale hL H')
    out.append('')
    return '\n'.join(out)


def lean_file(Ns, tactic='linear_combination'):
    parts = [LEAN_HEADER]
    for N in Ns:
        tau, lam = closed_form(N)
        ok, info = certify(N, tau, lam)
        assert ok
        parts.append(lean_theorems(N, tau, lam, info['Lf'], info['d'], tactic))
    parts.append('end PepGD\n')
    text = '\n'.join(parts)
    for bad in ('sorry', 'admit', 'native_decide', 'axiom', '"', 'attribute', '#', 'macro', 'syntax',
                'notation', 'opaque'):
        assert bad not in text, bad
    return text


# ---------------------------------------------------------------- driver

def label(p):
    return '*' if p == STAR else str(p)


def certify(N, tau, lam):
    """Return (ok, info) for an exact candidate."""
    info = {}
    fc = f_coefficients(N, lam)
    info['f_cancel'] = all(v == 0 for v in fc.values())
    info['lambda_nonneg'] = all(v >= 0 for v in lam.values())
    S = gram_matrix(N, tau, lam)
    info['S'] = S
    try:
        Lf, d = ldlt(S)
    except ValueError as e:
        info['ldlt_error'] = str(e)
        return False, info
    info['Lf'], info['d'] = Lf, d
    info['ldlt_ok'] = check_ldlt(S, Lf, d)
    info['rank'] = sum(1 for x in d if x != 0)
    info['random_identity'] = random_identity_check(N, tau, lam, Lf, d)
    ok = info['f_cancel'] and info['lambda_nonneg'] and info['ldlt_ok'] and info['random_identity']
    return ok, info


def to_json(N, tau, lam, info, sdp, sym_ok):
    n = N + 2
    s = str
    basis = ['x0 - x*'] + ['g%d' % k for k in range(N + 1)]
    Lf, d = info['Lf'], info['d']
    w = []
    for k in range(n):
        w.append({'d': s(d[k]), 'w': {basis[j]: s(Lf[j][k]) for j in range(k, n) if Lf[j][k] != 0}})
    out = {
        'problem': 'gradient descent, step 1/L, f convex L-smooth; f(x_N) - f* <= L ||x0 - x*||^2 / (4N+2)',
        'N': N,
        'L': '1',
        'scaling': 'general L: same lambda, tau_L = L*tau; S_L = L*S in basis (x0 - x*, g0/L, ..., gN/L)',
        'identity': 'tau*||x0-x*||^2 - (f_N - f_*) - sum lambda_ij*Q_ij = u^T S u, '
                    'Q_ij = f_i - f_j - <g_j, x_i - x_j> - ||g_i - g_j||^2/(2L), g_* = 0',
        'basis_u': basis,
        'tau': s(tau),
        'lambda': [{'i': label(i), 'j': label(j), 'value': s(v)} for (i, j), v in lam.items() if v != 0],
        'lambda_formula': 'pair (k-1,k): k/(2N+1-k); pair (*,k): t_0 = lam_(0,1), '
                          't_k = lam_(k,k+1) - lam_(k-1,k), t_N = 1 - lam_(N-1,N); others 0',
        'S': [[s(v) for v in row] for row in info['S']],
        'ldlt': {'order': basis, 'Lf': [[s(v) for v in row] for row in Lf], 'd': [s(v) for v in d]},
        'sos': w,
        'rank_S': info['rank'],
        'checks': {
            'f_coefficients_cancel': info['f_cancel'],
            'lambda_nonneg': info['lambda_nonneg'],
            'ldlt_exact_and_d_nonneg': info['ldlt_ok'],
            'random_rational_identity': info['random_identity'],
            'sympy_general_L_identity': sym_ok,
        },
    }
    if sdp is not None:
        out['sdp_numeric'] = sdp
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('N', nargs='*', type=int, default=[1, 2, 3, 5])
    ap.add_argument('--no-sdp', action='store_true')
    ap.add_argument('--no-sympy', action='store_true')
    ap.add_argument('--print', action='store_true')
    ap.add_argument('--out', default=HERE)
    ap.add_argument('--lean', metavar='FILE', help='write a standalone Lean 4 file proving the given N')
    ap.add_argument('--lean-tactic', default='linear_combination', choices=['linear_combination', 'linarith'],
                    help='closing step of the unit lemmas (default: linear_combination with the certificate)')
    a = ap.parse_args()
    if a.lean:
        with open(a.lean, 'w') as fh:
            fh.write(lean_file(a.N, a.lean_tactic))
        print('wrote', a.lean)
        return
    allok = True
    for N in a.N:
        tau, lam = closed_form(N)
        ok, info = certify(N, tau, lam)
        sdp = None
        if not a.no_sdp:
            status, tnum, lnum = solve_sdp(N)
            rat = rationalize(N, tnum, lnum)
            rat_ok = rat is not None and certify(N, *rat)[0]
            # second solve on the chain + star pairs only: its optimum is unique and rounds exactly
            status2, tnum2, lnum2 = solve_sdp(N, support=chain_star_pairs(N))
            rat2 = rationalize(N, tnum2, lnum2)
            rat2_ok = rat2 is not None and certify(N, *rat2)[0]
            rat2_eq = rat2 is not None and rat2[1] == lam
            sdp = {'solver': 'CLARABEL',
                   'all_pairs': {'status': status, 'tau': '%.10g' % tnum,
                                 'lambda_nonzero': {'%s,%s' % (label(i), label(j)): '%.6g' % v
                                                    for (i, j), v in lnum.items() if v > 1e-6},
                                 'rationalized_lambda_certifies': rat_ok},
                   'chain_star_pairs': {'status': status2, 'tau': '%.10g' % tnum2,
                                        'lambda_nonzero': {'%s,%s' % (label(i), label(j)): '%.8g' % v
                                                           for (i, j), v in lnum2.items() if v > 1e-6},
                                        'rationalized_lambda_certifies': rat2_ok,
                                        'rationalized_equals_closed_form': rat2_eq},
                   'tau_exact_float': '%.10g' % (1 / (4 * N + 2))}
        sym_ok = None
        if ok and not a.no_sympy:
            sym_ok = symbolic_general_L_check(N, tau, lam, info['Lf'], info['d'])
            ok = ok and sym_ok
        print('N=%d tau=%s ok=%s rank=%s d=%s' % (N, tau, ok, info.get('rank'),
              [str(x) for x in info.get('d', [])]))
        if sdp:
            A, B = sdp['all_pairs'], sdp['chain_star_pairs']
            print('   sdp all pairs: %s tau=%s (1/(4N+2)=%s), %d nonzero lambda, rounded certifies=%s'
                  % (A['status'], A['tau'], sdp['tau_exact_float'], len(A['lambda_nonzero']),
                     A['rationalized_lambda_certifies']))
            print('   sdp chain+star: %s tau=%s, rounded certifies=%s, equals closed form=%s'
                  % (B['status'], B['tau'], B['rationalized_lambda_certifies'],
                     B['rationalized_equals_closed_form']))
        if not ok:
            print('   FAILED:', {k: v for k, v in info.items() if k not in ('S', 'Lf', 'd')})
            allok = False
            continue
        if a.print:
            for nm in ('S', 'Lf'):
                print('  ', nm)
                for row in info[nm]:
                    print('    ', [str(v) for v in row])
            print('   lambda:', {'%s,%s' % (label(i), label(j)): str(v) for (i, j), v in lam.items() if v})
        path = os.path.join(a.out, 'gd_N%d.json' % N)
        with open(path, 'w') as fh:
            json.dump(to_json(N, tau, lam, info, sdp, sym_ok), fh, indent=1)
            fh.write('\n')
        print('   wrote', path)
    sys.exit(0 if allok else 1)


if __name__ == '__main__':
    main()
