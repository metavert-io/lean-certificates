#!/usr/bin/env python3
"""cspenc.py: the CNF encoding of "Pol(A, B) satisfies the minor condition Sigma", mirroring CspPoly (Lean, CspPoly/Basic.lean).

Every clause carries a reason, exactly as `CspPoly.Reason` / `Reason.clause` in CspPoly/Basic.lean:
  ('alo', s, xs)              s(xs) takes some value b < nB
  ('amo', s, xs, b, c)        s(xs) is not both b and c
  ('pol', s, ri, rows, bs)    the columns of rows (tuples of relation ri in A) do not map onto bs (not in R^B)
  ('idn', qi, as, b, fwd)     identity qi under the assignment as: one side = b implies the other side = b
Variables: var(s, xs, b) = 1 + ((code(xs) * ns + s) * nB + b), code little-endian base nA (Lean `CspPoly.var`).
DIMACS literals: +v for `pl v`, -v for `nl v`.

Library use (see run_case.py): build a Template and a Cond, call reasons(T, C, amo=...), clause(T, C, r).
This module only encodes; it never runs downloaded code and has no side effects on import.
"""
import itertools


def code(n, xs):
    c = 0
    for a in reversed(xs):
        c = a + n * c
    return c


class Template:
    """rels: list of (arity, memA, memB) with memA/memB functions on tuples of ints (mirror the Lean Bool tests)."""

    def __init__(self, nA, nB, rels, name=''):
        self.nA, self.nB, self.rels, self.name = nA, nB, rels, name

    def tuplesA(self, ri):
        r, memA, _ = self.rels[ri]
        return [t for t in itertools.product(range(self.nA), repeat=r) if memA(t)]

    def forbiddenB(self, ri):
        r, _, memB = self.rels[ri]
        return [t for t in itertools.product(range(self.nB), repeat=r) if not memB(t)]


class Cond:
    """ar: arities of symbols 0, 1, ...; ids: list of (nv, s, lhs, t, rhs) (Lean `Ident`)."""

    def __init__(self, ar, ids, name=''):
        self.ar, self.ids, self.name = list(ar), list(ids), name


def var(T, C, s, xs, b):
    return 1 + ((code(T.nA, xs) * len(C.ar) + s) * T.nB + b)


def col(rows, j):
    return tuple(t[j] for t in rows)


def subst(as_, vs):
    return tuple(as_[i] for i in vs)


def dedup(lits):
    out = []
    for l in lits:
        if l not in out:
            out.append(l)
    return out


def clause(T, C, r):
    k = r[0]
    if k == 'alo':
        _, s, xs = r
        return [var(T, C, s, xs, b) for b in range(T.nB)]
    if k == 'amo':
        _, s, xs, b, c = r
        return [-var(T, C, s, xs, b), -var(T, C, s, xs, c)]
    if k == 'pol':
        _, s, ri, rows, bs = r
        ar = T.rels[ri][0]
        return dedup([-var(T, C, s, col(rows, j), bs[j]) for j in range(ar)])
    if k == 'idn':
        _, qi, as_, b, fwd = r
        nv, s, lhs, t, rhs = C.ids[qi]
        L, R = subst(as_, lhs), subst(as_, rhs)
        if fwd:
            return [-var(T, C, s, L, b), var(T, C, t, R, b)]
        return [-var(T, C, t, R, b), var(T, C, s, L, b)]
    raise ValueError(k)


def reasons_iter(T, C, amo=True, families=('alo', 'amo', 'pol', 'idn')):
    """All reasons of the full encoding, in a fixed order (a generator). Tautological identity clauses are skipped."""
    ns = len(C.ar)
    if 'alo' in families:
        for s in range(ns):
            for xs in itertools.product(range(T.nA), repeat=C.ar[s]):
                yield ('alo', s, xs)
    if amo and 'amo' in families:
        for s in range(ns):
            for xs in itertools.product(range(T.nA), repeat=C.ar[s]):
                for b in range(T.nB):
                    for c in range(b + 1, T.nB):
                        yield ('amo', s, xs, b, c)
    if 'pol' in families:
        for s in range(ns):
            for ri in range(len(T.rels)):
                tA = T.tuplesA(ri)
                fB = T.forbiddenB(ri)
                for rows in itertools.product(tA, repeat=C.ar[s]):
                    for bs in fB:
                        yield ('pol', s, ri, rows, bs)
    if 'idn' in families:
        for qi, (nv, s, lhs, t, rhs) in enumerate(C.ids):
            for as_ in itertools.product(range(T.nA), repeat=nv):
                L, R = subst(as_, lhs), subst(as_, rhs)
                if s == t and L == R:
                    continue
                for b in range(T.nB):
                    yield ('idn', qi, as_, b, True)
                    yield ('idn', qi, as_, b, False)


def reasons(T, C, amo=True, families=('alo', 'amo', 'pol', 'idn')):
    return list(reasons_iter(T, C, amo, families))


def write_dimacs(path, T, C, rs):
    """Write the CNF of the reasons rs (any iterable); returns (max variable, number of clauses)."""
    import os
    nvars = 0
    n = 0
    tmp = path + '.body'
    with open(tmp, 'w') as f:
        for r in rs:
            c = clause(T, C, r)
            n += 1
            for l in c:
                if abs(l) > nvars:
                    nvars = abs(l)
            f.write(' '.join(map(str, c)) + ' 0\n')
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nvars, n))
        with open(tmp) as g:
            while True:
                b = g.read(1 << 20)
                if not b:
                    break
                f.write(b)
    os.remove(tmp)
    return nvars, n


def pick(rs_iter, ids):
    """The reasons at the 1-based positions ids (sorted), from an iterable in encoding order."""
    want = sorted(ids)
    out = []
    k = 0
    for i, r in enumerate(rs_iter, start=1):
        if k < len(want) and i == want[k]:
            out.append(r)
            k += 1
            if k == len(want):
                break
    if k != len(want):
        raise ValueError('ids out of range')
    return out


def lean_list(xs):
    return '[' + ', '.join(str(int(x)) for x in xs) + ']'


def lean_reason(r):
    k = r[0]
    if k == 'alo':
        return '.alo %d %s' % (r[1], lean_list(r[2]))
    if k == 'amo':
        return '.amo %d %s %d %d' % (r[1], lean_list(r[2]), r[3], r[4])
    if k == 'pol':
        return '.pol %d %d [%s] %s' % (r[1], r[2], ', '.join(lean_list(t) for t in r[3]), lean_list(r[4]))
    if k == 'idn':
        return '.idn %d %s %d %s' % (r[1], lean_list(r[2]), r[3], 'true' if r[4] else 'false')
    raise ValueError(k)


# ---------------------------------------------------------------- named templates and conditions (mirror Lean)

def digraph(nA, nB, EA, EB, name=''):
    """Lean `CspPoly.digraph nA nB EA EB`: one binary relation, memA t = EA t0 t1."""
    return Template(nA, nB, [(2, lambda t: EA(t[0], t[1]), lambda t: EB(t[0], t[1]))], name)


def clique(n):
    return lambda a, b: a != b


def id1(lhs, rhs, nv):
    """Lean `Id1.toIdent` for symbol 0: (nv, 0, lhs, 0, rhs)."""
    return (nv, 0, tuple(lhs), 0, tuple(rhs))


SIGGERS4 = ((0, 1, 2, 0), (1, 0, 1, 2), 3)
SIGGERS6 = ((0, 1, 0, 2, 1, 2), (1, 0, 2, 0, 2, 1), 3)
OLSAK = [((0, 0, 1, 1, 1, 0), (0, 1, 0, 1, 0, 1), 2), ((0, 1, 0, 1, 0, 1), (1, 0, 0, 0, 1, 1), 2)]


def cond1(m, nv, qs, name=''):
    """Lean `cond1 m nv qs` with qs a list of (lhs, rhs)."""
    return Cond([m], [id1(l, r, nv) for (l, r) in qs], name)
