"""exact.py -- exact rational helpers shared by sos.py and psd.py.

Everything here works over python-flint's fmpq (exact rationals).  The
independent certificate checker (certcheck.py) deliberately does NOT import
this module: it re-does all arithmetic with Python's fractions.Fraction.

Contents
  to_q(x)                 int / str "3/4" / Fraction / float (exact binary value) / sympy Rational -> fmpq
  qstr(x)                 fmpq -> "3/4", "-5", "0"
  parse_poly(s, vars)     sympy-parsable string -> {exponent tuple: fmpq}  (no zero coefficients)
  padd / pmul / pscale / peval / pdeg / is_homogeneous / terms_json
  ldl(Q)                  exact LDL^T (no pivoting).  L unit lower triangular, d >= 0.  A zero pivot is
                          accepted only if the whole remaining column is zero; a negative pivot raises LDLError.
  solve_exact(M, r)       exact solve of a square system (flint), rank-deficient systems via rref
  nullspace_cols(V, N)    integer basis of {w : V w = 0}
  round_q(x, mode, k)     float -> fmpq: mode "pow2" (denominator 2^k) or "limit" (limit_denominator(k))
  bitsize(x)              (numerator bits, denominator bits)
"""
from fractions import Fraction
import math

from flint import fmpq, fmpq_mat


class LDLError(Exception):
    pass


# ----------------------------------------------------------------------------- scalars

def to_q(x):
    if isinstance(x, fmpq):
        return x
    if isinstance(x, bool):
        raise TypeError("bool is not a rational")
    if isinstance(x, int):
        return fmpq(x)
    if isinstance(x, Fraction):
        return fmpq(x.numerator, x.denominator)
    if isinstance(x, str):
        f = Fraction(x.strip())
        return fmpq(f.numerator, f.denominator)
    if isinstance(x, float):
        f = Fraction(x)
        return fmpq(f.numerator, f.denominator)
    if hasattr(x, "p") and hasattr(x, "q"):  # sympy Rational / Integer
        return fmpq(int(x.p), int(x.q))
    raise TypeError("cannot convert %r to a rational" % (x,))


def qstr(x):
    return str(to_q(x))


def qfloat(x):
    """safe float of a (possibly huge) rational."""
    x = to_q(x)
    return float(Fraction(int(x.p), int(x.q)))


def primitive(w):
    """scale a rational vector to a primitive integer vector (first nonzero entry positive)."""
    w = [to_q(x) for x in w]
    den = 1
    for x in w:
        den = den * int(x.q) // math.gcd(den, int(x.q))
    w = [x * den for x in w]
    g = 0
    for x in w:
        g = math.gcd(g, int(x.p))
    if g > 1:
        w = [x / g for x in w]
    nz = next((x for x in w if x != 0), None)
    if nz is not None and nz < 0:
        w = [-x for x in w]
    return w


def bitsize(x):
    x = to_q(x)
    return (abs(int(x.p)).bit_length(), int(x.q).bit_length())


def round_q(x, mode, k):
    x = float(x)
    if mode == "pow2":
        return fmpq(int(round(x * (2 ** k))), 2 ** k)
    if mode == "limit":
        f = Fraction(x).limit_denominator(int(k))
        return fmpq(f.numerator, f.denominator)
    raise ValueError(mode)


# ----------------------------------------------------------------------------- polynomials

def parse_poly(s, varnames):
    """Parse a sympy-style polynomial string over the given variables into {exp: fmpq}."""
    import sympy
    from sympy.parsing.sympy_parser import (parse_expr, standard_transformations,
                                            convert_xor, rationalize)
    syms = [sympy.Symbol(v) for v in varnames]
    local = dict(zip(varnames, syms))
    expr = parse_expr(str(s), local_dict=local,
                      transformations=standard_transformations + (convert_xor, rationalize))
    expr = sympy.nsimplify(expr, rational=True) if expr.has(sympy.Float) else expr
    extra = expr.free_symbols - set(syms)
    if extra:
        raise ValueError("polynomial %r uses unknown symbols %s" % (s, sorted(map(str, extra))))
    poly = sympy.Poly(sympy.expand(expr), *syms, domain="QQ")
    out = {}
    for mon, coeff in poly.terms():
        c = to_q(coeff)
        if c != 0:
            out[tuple(int(e) for e in mon)] = c
    return out


def padd(p, q, s=1):
    s = to_q(s)
    r = dict(p)
    for e, c in q.items():
        v = r.get(e, fmpq(0)) + s * c
        if v == 0:
            r.pop(e, None)
        else:
            r[e] = v
    return r


def pscale(p, s):
    s = to_q(s)
    if s == 0:
        return {}
    return {e: s * c for e, c in p.items()}


def eadd(*es):
    return tuple(sum(t) for t in zip(*es))


def pmul(p, q):
    r = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = eadd(e1, e2)
            r[e] = r.get(e, fmpq(0)) + c1 * c2
    return {e: c for e, c in r.items() if c != 0}


def pdeg(p):
    return max((sum(e) for e in p), default=-1)


def is_homogeneous(p, d=None):
    degs = {sum(e) for e in p}
    if not degs:
        return True
    if len(degs) != 1:
        return False
    return d is None or degs == {d}


def mono_eval(e, pt):
    v = fmpq(1)
    for ei, xi in zip(e, pt):
        if ei:
            v *= xi ** ei
    return v


def peval(p, pt):
    pt = [to_q(x) for x in pt]
    return sum((c * mono_eval(e, pt) for e, c in p.items()), fmpq(0))


def monokey(e):
    """graded, then descending lex (a^2, ab, ac, b^2, ...)."""
    return (sum(e), tuple(-x for x in e))


def terms_json(p):
    return [[qstr(c), list(e)] for e, c in sorted(p.items(), key=lambda t: monokey(t[0])) if c != 0]


def pstr(p, varnames):
    if not p:
        return "0"
    parts = []
    for e, c in sorted(p.items(), key=lambda t: monokey(t[0])):
        mon = "*".join(v if k == 1 else "%s^%d" % (v, k) for v, k in zip(varnames, e) if k)
        parts.append("(%s)%s" % (qstr(c), ("*" + mon) if mon else ""))
    return " + ".join(parts)


# ----------------------------------------------------------------------------- linear algebra

def ldl(Q):
    """Exact LDL^T of a symmetric rational matrix (list of lists), no pivoting."""
    n = len(Q)
    A = [[to_q(x) for x in row] for row in Q]
    for i in range(n):
        if len(A[i]) != n:
            raise LDLError("matrix is not square")
        for j in range(i):
            if A[i][j] != A[j][i]:
                raise LDLError("matrix is not symmetric at (%d,%d)" % (i, j))
    zero, one = fmpq(0), fmpq(1)
    L = [[one if i == j else zero for j in range(n)] for i in range(n)]
    d = [zero] * n
    for k in range(n):
        dk = A[k][k]
        if dk < 0:
            raise LDLError("negative pivot %.4g at index %d" % (qfloat(dk), k))
        if dk == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    raise LDLError("zero pivot at index %d with nonzero entry below it (row %d)" % (k, i))
            continue
        d[k] = dk
        col = [A[i][k] for i in range(k + 1, n)]
        for ii, a in enumerate(col):
            if a != 0:
                L[k + 1 + ii][k] = a / dk
        for ii, a in enumerate(col):
            if a == 0:
                continue
            i = k + 1 + ii
            lik = L[i][k]
            Ai = A[i]
            for jj in range(ii + 1):
                b = col[jj]
                if b != 0:
                    Ai[k + 1 + jj] -= lik * b
    return L, d


def mat(rows):
    n, m = len(rows), (len(rows[0]) if rows else 0)
    return fmpq_mat(n, m, [to_q(x) for row in rows for x in row])


def unmat(M):
    return [[M[i, j] for j in range(M.ncols())] for i in range(M.nrows())]


def solve_exact(M_rows, r):
    """Solve M x = r exactly (M square).  Singular but consistent systems: rref, free variables = 0."""
    n = len(r)
    if n == 0:
        return []
    M = mat(M_rows)
    b = fmpq_mat(n, 1, [to_q(x) for x in r])
    try:
        x = M.solve(b)
        return [x[i, 0] for i in range(n)]
    except ZeroDivisionError:
        pass
    aug = fmpq_mat(n, n + 1, [to_q(v) for i in range(n) for v in (list(M_rows[i]) + [r[i]])])
    R, rank = aug.rref()
    x = [fmpq(0)] * n
    for i in range(rank):
        p = next(j for j in range(n + 1) if R[i, j] != 0)
        if p == n:
            raise LDLError("inconsistent linear system (no exact solution in this basis)")
        x[p] = R[i, n]
    return x


def nullspace_cols(V, N):
    """Basis (list of integer vectors of length N) of {w in Q^N : v.w = 0 for all v in V}."""
    if not V:
        return [[fmpq(1) if i == j else fmpq(0) for i in range(N)] for j in range(N)]
    R, rank = mat(V).rref()
    pivots = []
    for i in range(rank):
        pivots.append(next(j for j in range(N) if R[i, j] != 0))
    free = [j for j in range(N) if j not in set(pivots)]
    cols = []
    for f in free:
        w = [fmpq(0)] * N
        w[f] = fmpq(1)
        for i, p in enumerate(pivots):
            w[p] = -R[i, f]
        cols.append(primitive(w))
    return cols
