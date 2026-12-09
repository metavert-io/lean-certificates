#!/usr/bin/env python3
"""conditions.py: digraph templates and named minor conditions (Python mirrors of CspPoly's Lean definitions), and a
plain SAT check of "Pol(HOST) satisfies a condition" with an independent check of any model found.

  python3 conditions.py cond HOST NAME [ARGS] [--cap S]        named: cyclic N, wnu N, hm N, olsak, siggers4, siggers6
  python3 conditions.py sigmaAI HOST TARGET OBST [--cap S]     Sigma(TARGET, OBST) of Barto-Bulin-Krokhin-Oprsal, Sec. 3.2

Digraphs (vertices 0..n-1; for C2pp and C202 the vertices a, b, 1, 2 of Starke's thesis, arXiv 2402.16729, are 0..3):
  C2pp = C_2^{++}: a<->b, a->1, b->1, 1->2        C202 = C_2^{0,2}: a<->b, a->1, a->2, b->1, b->2, 1->2
  C2, C3 (directed cycles), K3; any other digraph as 'n:u-v,u-v,...'.
This is a search tool, not a certificate: a SAT answer is checked here, an UNSAT answer is certified by run_case.py.
CaDiCaL comes from $CSP_SATBIN if set, else from PATH.
"""
import itertools
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, HERE)
import cspenc as E  # noqa: E402

DIGRAPHS = {
    'C2pp': (4, [(0, 1), (1, 0), (0, 2), (1, 2), (2, 3)]),
    'C202': (4, [(0, 1), (1, 0), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]),
    'C2': (2, [(0, 1), (1, 0)]),
    'C3': (3, [(0, 1), (1, 2), (2, 0)]),
    'K3': (3, [(a, b) for a in range(3) for b in range(3) if a != b]),
}


def satbin(name):
    d = os.environ.get('CSP_SATBIN')
    return os.path.join(d, name) if d else name


def parse_digraph(s):
    if s in DIGRAPHS:
        return DIGRAPHS[s]
    n, es = s.split(':')
    return int(n), [tuple(map(int, e.split('-'))) for e in es.split(',') if e]


def template(host):
    n, E_ = parse_digraph(host)
    es = set(E_)
    return E.digraph(n, n, lambda a, b: (a, b) in es, lambda a, b: (a, b) in es, host), n, E_


def sigma_AI(target, obst):
    """Sigma(A, I) of Barto-Bulin-Krokhin-Oprsal Sec. 3.2 with A = target digraph, I = obstruction digraph (Lean
    `CspPoly.sigmaAI`). Symbols: f_v (v in V(I)) of arity |A|, then g_e (e in E(I)) of arity |E(A)|."""
    nA, EA = parse_digraph(target)
    nI, EI = parse_digraph(obst)
    srcs = tuple(u for (u, w) in EA)
    tgts = tuple(w for (u, w) in EA)
    ar = [nA] * nI + [len(EA)] * len(EI)
    ids = []
    for k, (u, w) in enumerate(EI):
        g = nI + k
        ids.append((nA, u, tuple(range(nA)), g, srcs))
        ids.append((nA, w, tuple(range(nA)), g, tgts))
    return E.Cond(ar, ids, 'Sigma(%s,%s)' % (target, obst))


def named(name, args):
    """Named minor conditions, as the Lean definitions of the same name in CspPoly/Basic.lean."""
    if name == 'cyclic':      # Lean: cond1 n n [cyclic (n - 1)]
        n = int(args[0])
        return E.Cond([n], [(n, 0, tuple(range(n)), 0, tuple(list(range(1, n)) + [0]))], 'Sigma_%d' % n)
    if name == 'hm':          # Lean: hm n (Hagemann-Mitschke chain)
        n = int(args[0])
        ids = [(2, 0, (0, 0, 0), 0, (0, 1, 1))]
        for i in range(n - 1):
            ids.append((2, i, (0, 0, 1), i + 1, (0, 1, 1)))
        ids.append((2, n - 1, (0, 0, 1), n - 1, (1, 1, 1)))
        return E.Cond([3] * n, ids, 'HM(%d)' % n)
    if name == 'olsak':       # Lean: cond1 6 2 olsak
        return E.cond1(6, 2, [(l, r) for (l, r, _) in E.OLSAK], 'olsak')
    if name == 'siggers4':    # Lean: cond1 4 3 [siggers4]
        return E.cond1(4, 3, [(E.SIGGERS4[0], E.SIGGERS4[1])], 'siggers4')
    if name == 'siggers6':    # Lean: cond1 6 3 [siggers6]
        return E.cond1(6, 3, [(E.SIGGERS6[0], E.SIGGERS6[1])], 'siggers6')
    if name == 'wnu':         # Lean: cond1 n 2 (wnu n)
        n = int(args[0])
        terms = [tuple(1 if j == i else 0 for j in range(n)) for i in range(n)]
        return E.Cond([n], [(2, 0, terms[i], 0, terms[i + 1]) for i in range(n - 1)], 'WNU(%d)' % n)
    raise SystemExit('unknown condition ' + name)


def solve(T, C, cap):
    with tempfile.TemporaryDirectory() as td:
        cnf = os.path.join(td, 'x.cnf')
        t0 = time.time()
        nv, nc = E.write_dimacs(cnf, T, C, E.reasons_iter(T, C, amo=True))
        tg = time.time() - t0
        t0 = time.time()
        p = subprocess.run([satbin('cadical'), '-q', '-t', str(cap), cnf], capture_output=True, text=True)
        ts = time.time() - t0
        out = p.stdout
        if 's SATISFIABLE' in out:
            vals = set()
            for l in out.splitlines():
                if l.startswith('v '):
                    vals.update(int(x) for x in l[2:].split() if int(x) > 0)
            return 'SAT', nv, nc, tg, ts, vals
        if 's UNSATISFIABLE' in out:
            return 'UNSAT', nv, nc, tg, ts, None
        return 'UNKNOWN', nv, nc, tg, ts, None


def decode_and_check(T, C, vals):
    """Read the operations from the model and check polymorphism + identities directly (independent of the CNF)."""
    ops = []
    for s, ar in enumerate(C.ar):
        tab = {}
        for xs in itertools.product(range(T.nA), repeat=ar):
            bs = [b for b in range(T.nB) if E.var(T, C, s, xs, b) in vals]
            if len(bs) != 1:
                return False, 'not a function at %r %r' % (s, xs)
            tab[xs] = bs[0]
        ops.append(tab)
    for s, ar in enumerate(C.ar):
        for ri, (r, memA, memB) in enumerate(T.rels):
            tA = T.tuplesA(ri)
            for rows in itertools.product(tA, repeat=ar):
                img = tuple(ops[s][tuple(t[j] for t in rows)] for j in range(r))
                if not memB(img):
                    return False, 'not a polymorphism: symbol %d' % s
    for (nv, s, lhs, t, rhs) in C.ids:
        for as_ in itertools.product(range(T.nA), repeat=nv):
            if ops[s][tuple(as_[i] for i in lhs)] != ops[t][tuple(as_[i] for i in rhs)]:
                return False, 'identity fails'
    return True, ops


def main():
    args = sys.argv[1:]
    cap = 300
    if '--cap' in args:
        i = args.index('--cap')
        cap = int(args[i + 1])
        del args[i:i + 2]
    if not args or args[0] not in ('cond', 'sigmaAI'):
        raise SystemExit(__doc__)
    if args[0] == 'sigmaAI':
        host, target, obst = args[1], args[2], args[3]
        T, _, _ = template(host)
        C = sigma_AI(target, obst)
    else:
        host = args[1]
        T, _, _ = template(host)
        C = named(args[2], args[3:])
    res, nv, nc, tg, ts, vals = solve(T, C, cap)
    msg = 'Pol(%s) |= %s : %s | vars %d clauses %d | gen %.1fs solve %.1fs' % (host, C.name, res, nv, nc, tg, ts)
    if res == 'SAT':
        ok, info = decode_and_check(T, C, vals)
        msg += ' | model check: %s' % ('OK' if ok else 'FAILED ' + str(info))
    print(msg, flush=True)


if __name__ == '__main__':
    main()
