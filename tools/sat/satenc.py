#!/usr/bin/env python3
"""satenc.py: Python mirrors of the CNF generators in SatCert/Encodings.lean.

Each function returns the clause list (DIMACS signed ints) that the Lean definition of the same name produces,
clause for clause and in the same order, so that an LRAT proof found for the DIMACS file can be replayed by the
kernel against the CNF that Lean generates itself (clause ids are positions). Literal order inside a clause
does not matter to the LRAT checker; clause order and the dropping of clauses do.

  sinz_at_most(ys, K, base)            Lean: sinzAtMost      (Sinz, rectangular registers base + (i-1) K + j)
  sinz_at_least(xs, k, base)           Lean: sinzAtLeast     (at most n - k of the complements)
  pysat_at_most(xs, r, top)            Lean: pysatAtMost     (pysat CardEnc seqcounter, checked against pysat)
  pysat_at_least(xs, k, top)           Lean: pysatAtLeast
  seq_at_least_down(xs, k, base)       Lean: seqAtLeastDown  (a one-directional at-least counter)
  family_cnf(n, k, compat, forb)       Lean: familyCNF       (k pairwise compatible vertices, no forbidden set)
  lex_chain(vs, img, ebase)            Lean: lexChain        (same as tools/sat/symcheck_cnf.py)
  tot_at_most(xs, k, base)             Lean: totAtMost       (totalizer, heap-numbered: base + (t-1) C + s)
  tot_at_least(xs, k, base)            Lean: totAtLeast

Self-test: `python3 satenc.py --selftest` compares the pysat mirrors with pysat itself and checks the meaning of every
counter on all assignments of small inputs (needs the `python-sat` package).
Variables are DIMACS ints (positive = variable, negative = its negation); `xs`, `ys` are literal lists.
"""
import sys


def write_dimacs(path, clauses, nv=None, comments=()):
    nv = nv if nv is not None else max([abs(l) for c in clauses for l in c] + [0])
    with open(path, 'w') as f:
        for c in comments:
            f.write('c %s\n' % c)
        f.write('p cnf %d %d\n' % (nv, len(clauses)))
        for c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')


# ---------------------------------------------------------------- Sinz, rectangular registers
def sinz_var(K, base, i, j):
    return base + (i - 1) * K + j


def sinz_at_most(ys, K, base):
    n = len(ys)
    if K == 0:
        return [[-y] for y in ys]
    if n <= 1:
        return []
    s = lambda i, j: sinz_var(K, base, i, j)
    y = lambda i: ys[i - 1]
    out = [[-y(1), s(1, 1)]]
    for j in range(2, K + 1):
        out.append([-s(1, j)])
    for i in range(2, n):
        out.append([-y(i), s(i, 1)])
        out.append([-s(i - 1, 1), s(i, 1)])
        for j in range(2, K + 1):
            out.append([-y(i), -s(i - 1, j - 1), s(i, j)])
            out.append([-s(i - 1, j), s(i, j)])
        out.append([-y(i), -s(i - 1, K)])
    out.append([-y(n), -s(n - 1, K)])
    return out


def sinz_at_least(xs, k, base):
    if len(xs) < k:
        return [[]]
    return sinz_at_most([-x for x in xs], len(xs) - k, base)


# ---------------------------------------------------------------- pysat seqcounter
def pysat_var(r, top, d, j):
    if d == 0:
        return top + 2 * j - 1
    if d == 1:
        return top + 2 * j
    return top + 2 * r + (d - 2) * r + j


def pysat_at_most(xs, r, top):
    n = len(xs)
    if r == 0:
        return [[-x] for x in xs]
    if n <= r:
        return []
    if r + 1 == n:
        return [[-x for x in xs]]
    D = n - r - 1
    R = lambda d, j: pysat_var(r, top, d, j)
    out = []
    for d in range(D + 1):
        for j in range(1, r + 1):
            if j == 1:
                out.append([-xs[d], R(d, 1)])
            if d < D:
                out.append([-R(d, j), R(d + 1, j)])
            if j < r:
                out.append([-xs[d + j], -R(d, j), R(d, j + 1)])
            else:
                out.append([-xs[d + r], -R(d, r)])
    return out


def pysat_at_least(xs, k, top):
    return pysat_at_most([-x for x in xs], len(xs) - k, top)


# ---------------------------------------------------------------- a one-directional (down) counter
def tri_t(k, m):
    return sum(min(t, k) for t in range(1, m + 1))


def seq_at_least_down(xs, k, base):
    """base = the first register variable (for example n + 1 when the inputs are 1..n)."""
    n = len(xs)
    sv = lambda i, j: base + tri_t(k, i - 1) + (j - 1)

    def S(i, j):  # None = TRUE, False = FALSE
        if j == 0:
            return None
        if j > i or j > k:
            return False
        return sv(i, j)
    out = []

    def add(lits):
        c = []
        for x in lits:
            if x is None:
                return
            if x is False:
                continue
            c.append(x)
        st = set(c)
        if any(-l in st for l in st):
            return
        out.append(c)
    for i in range(1, n + 1):
        for j in range(1, min(i, k) + 1):
            add([-sv(i, j), S(i - 1, j), xs[i - 1]])
            add([-sv(i, j), S(i - 1, j), S(i - 1, j - 1)])
    if k > n:
        out.append([])
    elif k >= 1:
        out.append([sv(n, k)])
    return out


# ---------------------------------------------------------------- compatible families avoiding forbidden sets
def family_cnf(n, k, compat, forb):
    """compat(a, b) for 0 <= a < b < n; forb: list of lists of 0-based vertices (in the CNF's order)."""
    out = []
    for a in range(n):
        for b in range(n):
            if a < b and not compat(a, b):
                out.append([-(a + 1), -(b + 1)])
    for t in forb:
        out.append([-(v + 1) for v in t])
    out += sinz_at_least(list(range(1, n + 1)), k, n)
    return out


# ---------------------------------------------------------------- lex-leader chains (symcheck_cnf.py's format)
def lex_chain(vs, img, ebase):
    out = []
    n = len(vs)

    def E(q):
        return None if q == 0 else ebase + q - 1
    for q in range(n):
        x, y = vs[q], img[vs[q]]
        e, e1 = E(q), (E(q + 1) if q + 1 < n else 'NONE')
        pre = [] if e is None else [-e]
        cls = [pre + [-x, y]]
        if q + 1 < n:
            cls.append(pre + [-x, -y, e1])
            cls.append(pre + [x, y, e1])
        for c in cls:
            st = set(c)
            if any(-l in st for l in st):
                continue
            out.append(sorted(st, key=lambda v: (abs(v), v)))
    return out, ebase + max(n - 1, 0)


# ---------------------------------------------------------------- totalizer (SatEncodings' own numbering)
def _fold(cls):
    """Python mirror of SatEncodings.build: TRUE drops the clause, FALSE vanishes, tautologies drop, dedupe."""
    out = []
    for lits in cls:
        if any(x is True for x in lits):
            continue
        c = []
        for x in lits:
            if x is False:
                continue
            if x not in c:
                c.append(x)
        st = set(c)
        if any(-l in st for l in st):
            continue
        out.append(c)
    return out


def _neg(x):
    return (not x) if isinstance(x, bool) else -x


def tot_out(xs, C, base, t, lo, hi, s):
    if s == 0:
        return True
    if hi - lo < s:
        return False
    if hi - lo == 1:
        return xs[lo]
    return base + (t - 1) * C + s


def tot_node(xs, C, base, t, lo, mid, hi):
    out = []
    A, B = min(mid - lo, C), min(hi - mid, C)
    for a in range(A + 1):
        for b in range(B + 1):
            if 1 <= a + b <= C:
                out.append([_neg(tot_out(xs, C, base, 2 * t, lo, mid, a)), _neg(tot_out(xs, C, base, 2 * t + 1, mid, hi, b)),
                            tot_out(xs, C, base, t, lo, hi, a + b)])
    for a in range(A + 1):
        for b in range(B + 1):
            if a + b + 1 <= min(hi - lo, C):
                out.append([_neg(tot_out(xs, C, base, t, lo, hi, a + b + 1)), tot_out(xs, C, base, 2 * t, lo, mid, a + 1),
                            tot_out(xs, C, base, 2 * t + 1, mid, hi, b + 1)])
    return out


def tot_e(xs, C, base, f, t, lo, hi):
    if f == 0 or hi - lo <= 1:
        return []
    mid = lo + (hi - lo) // 2
    return tot_node(xs, C, base, t, lo, mid, hi) + tot_e(xs, C, base, f - 1, 2 * t, lo, mid) + \
        tot_e(xs, C, base, f - 1, 2 * t + 1, mid, hi)


def tot_at_most(xs, k, base):
    n = len(xs)
    return _fold(tot_e(xs, k + 1, base, n, 1, 0, n) + [[_neg(tot_out(xs, k + 1, base, 1, 0, n, k + 1))]])


def tot_at_least(xs, k, base):
    n = len(xs)
    return _fold(tot_e(xs, k, base, n, 1, 0, n) + [[tot_out(xs, k, base, 1, 0, n, k)]])


# ---------------------------------------------------------------- self-test
def _semantics(F, n, want, solver):
    """For every assignment of the inputs 1..n: F has a satisfying extension iff want(number of true inputs)."""
    bad = 0
    for bits in range(1 << n):
        cnt = bin(bits).count('1')
        with solver(bootstrap_with=F) as S:
            got = S.solve(assumptions=[(i + 1) if bits >> i & 1 else -(i + 1) for i in range(n)])
        bad += got != want(cnt)
    return bad


def selftest():
    import random
    ok = True
    try:
        from pysat.card import CardEnc, EncType
        from pysat.solvers import Solver
    except ImportError:
        print('pysat not available (pip install python-sat): self-test skipped')
        return True
    # pysat's own sequential counter against its mirror, clause for clause
    bad = 0
    cases = 0
    rng = random.Random(3)
    for n in range(1, 13):
        for trial in range(3):
            vs = rng.sample(range(1, 30), n)
            xs = [v if rng.random() < 0.7 else -v for v in vs]
            top = max(abs(x) for x in xs)
            for b in range(0, n + 1):
                ref = CardEnc.atleast(lits=xs, bound=b, top_id=top, encoding=EncType.seqcounter).clauses
                if [sorted(c) for c in ref] != [sorted(c) for c in pysat_at_least(xs, b, top)]:
                    bad += 1
                ref = CardEnc.atmost(lits=xs, bound=b, top_id=top, encoding=EncType.seqcounter).clauses
                if [sorted(c) for c in ref] != [sorted(c) for c in pysat_at_most(xs, b, top)]:
                    bad += 1
                cases += 2
    print('pysat seqcounter: %d cases, %d mismatches' % (cases, bad))
    ok = ok and bad == 0
    # meaning of every counter: a satisfying extension exists iff the bound holds
    mk = lambda **kw: Solver(name='cadical153', **kw)
    bad = 0
    cases = 0
    for n in range(1, 8):
        xs = list(range(1, n + 1))
        for k in range(0, n + 2):
            tests = [(sinz_at_least(xs, k, n), lambda c: c >= k),
                     (sinz_at_most(xs, k, n), lambda c: c <= k),
                     (seq_at_least_down(xs, k, n + 1), lambda c: c >= k),
                     (tot_at_most(xs, k, n), lambda c: c <= k),
                     (tot_at_least(xs, k, n), lambda c: c >= k)]
            for F, want in tests:
                bad += _semantics(F, n, want, mk)
                cases += 1 << n
    print('counter semantics: %d assignments, %d wrong' % (cases, bad))
    ok = ok and bad == 0
    print('SELFTEST', 'OK' if ok else 'FAILED')
    return ok


if __name__ == '__main__':
    if '--selftest' in sys.argv:
        sys.exit(0 if selftest() else 1)
    print(__doc__)
