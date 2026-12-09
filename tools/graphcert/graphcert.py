#!/usr/bin/env python3
"""graphcert.py: graphs, CNF encoders that mirror GraphCert's Lean generators, witnesses, and Lean certificates.

Graph specs (GRAPH, TARGET):
  petersen | grotzsch | chvatal | cycle:N | complete:N | mycielski:SPEC | kneser:N:K | paley:Q | json:PATH
  (json files hold {"n": N, "edges": [[a, b], ...]}). Edge lists are written exactly as the generator lists them;
  GraphCert's ofEdges ignores loops and pairs with an endpoint >= n.

Commands:
  info GRAPH                                   n, m, a greedy clique, degrees
  color-cnf GRAPH K OUT.cnf [--pre a,b,..]     GraphCert.colorCNF n K E pre        (DIMACS, same clause order)
  hom-cnf GRAPH TARGET OUT.cnf                 GraphCert.homCNF n m E F
  indep-cnf GRAPH K OUT.cnf                    SatEncodings.familyCNF n K (indepCompat E) []
  clique-cnf GRAPH K OUT.cnf                   SatEncodings.familyCNF n K (adjB E) []
  certify GRAPH --what chi|alpha|omega|nohom [--target TARGET] --name NAME --out DIR
        finds the value and its witness, proves the matching UNSAT instance (CaDiCaL --lrat, lrat-trim,
        cake_lpr must print `s VERIFIED UNSAT`), converts the trimmed proof with lrat2lean.py and writes
        DIR/NAME.lean (a Lean file importing GraphCert) plus DIR/NAME.json (hashes, sizes, times).

Solver runs: the SAT model searches use PySAT in-process (small instances only, capped at 60 s); the UNSAT proof
runs CaDiCaL as a subprocess, prefixed by $GRAPHCERT_SOLVER_PREFIX if set (e.g. a job-queue command line).
Binaries: cadical, lrat-trim, cake_lpr from $GRAPHCERT_SATBIN if set, else from PATH. Python helpers (the counter
mirrors in satenc.py, lrat2lean.py, dimacs_strict.py) are in tools/sat.
"""
import hashlib
import itertools
import json
import os
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.realpath(__file__))
SAT = os.path.join(os.path.dirname(HERE), 'sat')
sys.path.insert(0, SAT)
import satenc  # noqa: E402  (SatEncodings' Python mirrors: family_cnf, sinz_at_least)


def satbin(name):
    d = os.environ.get('GRAPHCERT_SATBIN')
    return os.path.join(d, name) if d else name


# ---------------------------------------------------------------- graphs
def cycle(n):
    return n, [(i, (i + 1) % n) for i in range(n)]


def complete(n):
    return n, [(a, b) for a in range(n) for b in range(a + 1, n)]


def petersen():
    """Outer 5-cycle 0..4, spokes i - i+5, inner pentagram 5+i - 5+(i+2)%5."""
    E = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
        [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return 10, E


def mycielski(g):
    """Mycielskian: vertices 0..n-1, copies n..2n-1 (copy of v joined to the neighbours of v), hub 2n."""
    n, E = g
    E2 = list(E)
    for (a, b) in E:
        E2.append((a, n + b))
        E2.append((b, n + a))
    E2 += [(n + i, 2 * n) for i in range(n)]
    return 2 * n + 1, E2


def kneser(N, K):
    subs = list(itertools.combinations(range(N), K))
    E = [(i, j) for i in range(len(subs)) for j in range(i + 1, len(subs)) if not set(subs[i]) & set(subs[j])]
    return len(subs), E


def paley(q):
    qr = {(x * x) % q for x in range(1, q)}
    return q, [(a, b) for a in range(q) for b in range(a + 1, q) if (b - a) % q in qr]


def chvatal():
    """The Chvatal graph (12 vertices, 24 edges, triangle-free, 4-regular, chromatic number 4)."""
    E = [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9),
         (4, 5), (4, 8), (5, 10), (5, 11), (6, 10), (6, 11), (7, 8), (7, 11), (8, 10), (9, 10), (9, 11)]
    return 12, E


def parse_graph(spec):
    if spec == 'petersen':
        return petersen()
    if spec == 'grotzsch':
        return mycielski(cycle(5))
    if spec == 'chvatal':
        return chvatal()
    if spec.startswith('cycle:'):
        return cycle(int(spec[6:]))
    if spec.startswith('complete:'):
        return complete(int(spec[9:]))
    if spec.startswith('mycielski:'):
        return mycielski(parse_graph(spec[10:]))
    if spec.startswith('kneser:'):
        _, N, K = spec.split(':')
        return kneser(int(N), int(K))
    if spec.startswith('paley:'):
        return paley(int(spec[6:]))
    if spec.startswith('json:'):
        d = json.load(open(spec[5:]))
        return d['n'], [tuple(e) for e in d['edges']]
    raise SystemExit('unknown graph spec: %s' % spec)


def adj(E, a, b):
    """GraphCert.adjB."""
    return any((x == a and y == b) or (x == b and y == a) for (x, y) in E)


def good_edges(n, E):
    """GraphCert.goodEdges: distinct ends, both below n, list order."""
    return [(a, b) for (a, b) in E if a != b and a < n and b < n]


# ---------------------------------------------------------------- encoders (mirrors; DIMACS literals)
def cell(k, v, c):
    return v * k + c + 1


def color_cnf(n, k, E, pre=()):
    cls = [[cell(k, v, c) for c in range(k)] for v in range(n)]
    for (a, b) in good_edges(n, E):
        for c in range(k):
            cls.append([-cell(k, a, c), -cell(k, b, c)])
    for i, v in enumerate(pre):
        cls.append([cell(k, v, i)])
    return cls


def hom_cnf(n, m, E, F):
    cls = [[cell(m, v, w) for w in range(m)] for v in range(n)]
    for (a, b) in good_edges(n, E):
        for w in range(m):
            for w2 in range(m):
                if w == w2 or not adj(F, w, w2):
                    cls.append([-cell(m, a, w), -cell(m, b, w2)])
    return cls


def indep_cnf(n, k, E):
    return satenc.family_cnf(n, k, lambda a, b: not adj(E, a, b), [])


def clique_cnf(n, k, E):
    return satenc.family_cnf(n, k, lambda a, b: adj(E, a, b), [])


def write_dimacs(path, cls):
    nv = max([abs(l) for c in cls for l in c] + [0])
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cls)))
        for c in cls:
            f.write(' '.join(map(str, c)) + ' 0\n')


# ---------------------------------------------------------------- witnesses (PySAT, small instances)
def solve_model(cls, timeout=60.0, chunk=100000):
    """A satisfying assignment (set of true variables), None if UNSAT; stops with an error after `timeout` s.
    One solver object, conflict budgets of `chunk` between clock checks (timer interrupts do not fire on CaDiCaL)."""
    from pysat.solvers import Solver
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=cls) as S:
        while True:
            S.conf_budget(chunk)
            r = S.solve_limited()
            if r is not None:
                return set(l for l in S.get_model() if l > 0) if r else None
            if time.time() - t0 > timeout:
                raise SystemExit('model search timed out')


def find_coloring(n, k, E, pre=()):
    m = solve_model(color_cnf(n, k, E, pre))
    if m is None:
        return None
    col = []
    for v in range(n):
        col.append(next(c for c in range(k) if cell(k, v, c) in m))
    return col


def find_hom(n, m, E, F):
    mod = solve_model(hom_cnf(n, m, E, F))
    if mod is None:
        return None
    return [next(w for w in range(m) if cell(m, v, w) in mod) for v in range(n)]


def find_set(n, k, E, clique):
    cls = clique_cnf(n, k, E) if clique else indep_cnf(n, k, E)
    m = solve_model(cls)
    if m is None:
        return None
    return sorted(v for v in range(n) if (v + 1) in m)


def greedy_clique(n, E):
    best = []
    for s in range(n):
        C = [s]
        for v in range(n):
            if v not in C and all(adj(E, v, u) for u in C):
                C.append(v)
        if len(C) > len(best):
            best = C
    return sorted(best)


def max_set(n, E, clique):
    k, best = 1, [0] if n else []
    while True:
        S = find_set(n, k + 1, E, clique)
        if S is None:
            return best
        k, best = k + 1, S


# ---------------------------------------------------------------- the proof pipeline
def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def prove_unsat(cnf, tag):
    """CaDiCaL --lrat, lrat-trim, cake_lpr; returns stats. Raises unless cake_lpr prints `s VERIFIED UNSAT`."""
    pre = shlex.split(os.environ.get('GRAPHCERT_SOLVER_PREFIX', ''))
    lrat, trim = cnf[:-4] + '.lrat', cnf[:-4] + '.trim.lrat'
    t0 = time.time()
    r = subprocess.run(pre + [satbin('cadical'), '-q', '--lrat', cnf, lrat],
                       capture_output=True, text=True)
    t1 = time.time()
    if 's UNSATISFIABLE' not in r.stdout:
        raise SystemExit('%s: CaDiCaL did not report UNSAT (rc %d): %s' % (tag, r.returncode, r.stdout[-300:]))
    subprocess.run([satbin('lrat-trim'), '-q', cnf, lrat, trim], capture_output=True)
    os.remove(lrat)
    if not os.path.exists(trim) or os.path.getsize(trim) == 0:
        raise SystemExit('%s: lrat-trim wrote nothing' % tag)
    r2 = subprocess.run([satbin('cake_lpr'), cnf, trim], capture_output=True, text=True)
    t2 = time.time()
    if 's VERIFIED UNSAT' not in r2.stdout.splitlines():
        raise SystemExit('%s: cake_lpr did not verify: %s' % (tag, r2.stdout[-300:]))
    return {'cnf': os.path.basename(cnf), 'cnf_sha256': sha(cnf), 'trim_lrat': os.path.basename(trim),
            'trim_sha256': sha(trim), 'trim_bytes': os.path.getsize(trim), 'solve_s': round(t1 - t0, 3),
            'cake_lpr': 's VERIFIED UNSAT', 'check_s': round(t2 - t1, 3)}


def lrat_data(cnf, trim, name):
    r = subprocess.run([sys.executable, '-I', os.path.join(SAT, 'lrat2lean.py'), cnf, trim, name],
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit('lrat2lean failed: ' + r.stderr[-500:])
    return r.stdout, r.stderr.strip()


def lean_list(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def lean_edges(E):
    return '[' + ', '.join('(%d, %d)' % e for e in E) + ']'


def certify(args):
    n, E = parse_graph(args.graph)
    os.makedirs(args.out, exist_ok=True)
    base = os.path.join(args.out, args.name)
    info = {'graph': args.graph, 'n': n, 'edges': len(E), 'what': args.what,
            'utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}
    L = []
    if args.what == 'chi':
        K = greedy_clique(n, E)
        k = max(len(K), 1)
        col = find_coloring(n, k, E, K)
        while col is None:
            k += 1
            col = find_coloring(n, k, E, K)
        if k == len(K):
            raise SystemExit('chromatic number = clique size %d; use cliqueOK + colOK (no SAT needed)' % k)
        pre = K[:k - 1]
        cnf = base + '.cnf'
        write_dimacs(cnf, color_cnf(n, k - 1, E, pre))
        st = prove_unsat(cnf, args.name)
        data, dstat = lrat_data(cnf, cnf[:-4] + '.trim.lrat', 'steps')
        info.update(st, value=k, coloring=col, clique=pre, lrat2lean=dstat)
        L += ['import GraphCert.ColorCnf', '', '/-! %s: chromatic number %d (generated by graphcert.py) -/' %
              (args.graph, k), '', 'namespace GraphCert.Examples.%s' % args.name, '', 'open GraphCert', '',
              'def E : List (ℕ × ℕ) := ' + lean_edges(E), '', 'def col : List ℕ := ' + lean_list(col), '',
              'def K : List ℕ := ' + lean_list(pre), '', data.strip(), '',
              'theorem col_ok : colOK %d %d E col = true := by decide +kernel' % (n, k), '',
              'theorem K_ok : cliqueOK %d E K = true := by decide +kernel' % n, '',
              'set_option maxHeartbeats 0 in',
              'theorem cert : SatGlue.checkL (colorCNF %d %d E K) steps = true := by decide +kernel' % (n, k - 1), '',
              'theorem chromaticNumber_eq : (ofEdges %d E).chromaticNumber = %d :=' % (n, k),
              '  chromaticNumber_eq_of_checkL col_ok cert K_ok (by decide)', '',
              'end GraphCert.Examples.%s' % args.name]
    elif args.what in ('alpha', 'omega'):
        clique = args.what == 'omega'
        S = max_set(n, E, clique)
        cnf = base + '.cnf'
        write_dimacs(cnf, (clique_cnf if clique else indep_cnf)(n, len(S) + 1, E))
        st = prove_unsat(cnf, args.name)
        data, dstat = lrat_data(cnf, cnf[:-4] + '.trim.lrat', 'steps')
        info.update(st, value=len(S), set=S, lrat2lean=dstat)
        ok, comp, inv, thm = (('cliqueOK', 'adjB E', 'cliqueNum', 'cliqueNum_eq_of_checkL') if clique else
                              ('indepOK', 'indepCompat E', 'indepNum', 'indepNum_eq_of_checkL'))
        L += ['import GraphCert.IndepCnf', '', '/-! %s: %s %d (generated by graphcert.py) -/' %
              (args.graph, inv, len(S)), '', 'namespace GraphCert.Examples.%s' % args.name, '',
              'open GraphCert SatEncodings', '', 'def E : List (ℕ × ℕ) := ' + lean_edges(E), '',
              'def S : List ℕ := ' + lean_list(S), '', data.strip(), '',
              'theorem S_ok : %s %d E S = true := by decide +kernel' % (ok, n), '',
              'set_option maxHeartbeats 0 in',
              'theorem cert : SatGlue.checkL (familyCNF %d %d (%s) []) steps = true := by decide +kernel' %
              (n, len(S) + 1, comp), '',
              'theorem %s_eq : (ofEdges %d E).%s = %d := %s S_ok cert' % (inv, n, inv, len(S), thm), '',
              'end GraphCert.Examples.%s' % args.name]
    elif args.what == 'nohom':
        m, F = parse_graph(args.target)
        if find_hom(n, m, E, F) is not None:
            raise SystemExit('a homomorphism exists')
        cnf = base + '.cnf'
        write_dimacs(cnf, hom_cnf(n, m, E, F))
        st = prove_unsat(cnf, args.name)
        data, dstat = lrat_data(cnf, cnf[:-4] + '.trim.lrat', 'steps')
        info.update(st, target=args.target, lrat2lean=dstat)
        L += ['import GraphCert.HomCnf', '', '/-! no homomorphism %s -> %s (generated by graphcert.py) -/' %
              (args.graph, args.target), '', 'namespace GraphCert.Examples.%s' % args.name, '', 'open GraphCert',
              '', 'def E : List (ℕ × ℕ) := ' + lean_edges(E), '', 'def F : List (ℕ × ℕ) := ' + lean_edges(F), '',
              data.strip(), '', 'set_option maxHeartbeats 0 in',
              'theorem cert : SatGlue.checkL (homCNF %d %d E F) steps = true := by decide +kernel' % (n, m), '',
              'theorem no_hom : IsEmpty (ofEdges %d E →g ofEdges %d F) := isEmpty_hom_of_checkL cert' % (n, m), '',
              'end GraphCert.Examples.%s' % args.name]
    open(base + '.lean', 'w').write('\n'.join(L) + '\n')
    json.dump(info, open(base + '.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in info.items() if k not in ('coloring', 'set')}))


def main():
    import argparse
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('info')
    p.add_argument('graph')
    for c in ('color-cnf', 'indep-cnf', 'clique-cnf'):
        p = sub.add_parser(c)
        p.add_argument('graph')
        p.add_argument('k', type=int)
        p.add_argument('out')
        if c == 'color-cnf':
            p.add_argument('--pre', default='')
    p = sub.add_parser('hom-cnf')
    p.add_argument('graph')
    p.add_argument('target')
    p.add_argument('out')
    p = sub.add_parser('certify')
    p.add_argument('graph')
    p.add_argument('--what', required=True, choices=['chi', 'alpha', 'omega', 'nohom'])
    p.add_argument('--target')
    p.add_argument('--name', required=True)
    p.add_argument('--out', required=True)
    a = ap.parse_args()
    if a.cmd == 'info':
        n, E = parse_graph(a.graph)
        deg = [sum(1 for e in good_edges(n, E) if v in e) for v in range(n)]
        print(json.dumps({'n': n, 'm': len(E), 'greedy_clique': greedy_clique(n, E), 'deg_min': min(deg),
                          'deg_max': max(deg)}))
    elif a.cmd == 'color-cnf':
        n, E = parse_graph(a.graph)
        pre = [int(x) for x in a.pre.split(',') if x != '']
        write_dimacs(a.out, color_cnf(n, a.k, E, pre))
    elif a.cmd == 'hom-cnf':
        n, E = parse_graph(a.graph)
        m, F = parse_graph(a.target)
        write_dimacs(a.out, hom_cnf(n, m, E, F))
    elif a.cmd == 'indep-cnf':
        n, E = parse_graph(a.graph)
        write_dimacs(a.out, indep_cnf(n, a.k, E))
    elif a.cmd == 'clique-cnf':
        n, E = parse_graph(a.graph)
        write_dimacs(a.out, clique_cnf(n, a.k, E))
    elif a.cmd == 'certify':
        certify(a)


if __name__ == '__main__':
    main()
