#!/usr/bin/env python3
"""Check that the data in data/ and the Lean files agree, without running any solver.

    python3 scripts/check_data.py

For every SAT certificate in this repository: the Python mirror regenerates the CNF byte for byte, and
tools/sat/lrat2lean.py turns the stored trimmed proof into exactly the packed data that the Lean file contains.
For the CSP certificates the core reasons in reasons.json must also match the `rs` list in the Lean file, and for the
PSD examples tools/sos/emit_lean.py must reproduce each certificate section from its JSON. The kernel does not rely on
any of this (it checks the Lean files on its own); the script shows that the published data are the data behind them.
Needs only the Python standard library.
"""
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS = os.path.join(ROOT, 'tools')
sys.path.insert(0, os.path.join(TOOLS, 'sat'))
sys.path.insert(0, os.path.join(TOOLS, 'graphcert'))
sys.path.insert(0, os.path.join(TOOLS, 'csp'))
sys.dont_write_bytecode = True

import satenc  # noqa: E402
import graphcert  # noqa: E402
import cspenc  # noqa: E402
import cases as csp_cases  # noqa: E402

failures = []


def check(ok, what):
    print(('ok    ' if ok else 'FAIL  ') + what, flush=True)
    if not ok:
        failures.append(what)


def read(path):
    with open(path, encoding='utf-8') as f:
        return f.read()


def lrat2lean(cnf, trim, name, *extra):
    r = subprocess.run([sys.executable, '-I', os.path.join(TOOLS, 'sat', 'lrat2lean.py'), cnf, trim, name] + list(extra),
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit('lrat2lean failed on %s: %s' % (trim, r.stderr[-500:]))
    return r.stdout.strip()


def same_file(path, write):
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, 'x')
        write(p)
        with open(p, 'rb') as a, open(path, 'rb') as b:
            return a.read() == b.read()


def sat_examples():
    d = os.path.join(ROOT, 'data', 'sat')
    qr = {1, 2, 4, 8, 9, 13, 15, 16}
    F = satenc.family_cnf(17, 4, lambda a, b: ((a + 17 - b) % 17) in qr, [])
    check(same_file(os.path.join(d, 'paley17.cnf'), lambda p: satenc.write_dimacs(
        p, F, comments=['Paley(17): 4 pairwise adjacent vertices (SatEncodings.familyCNF 17 4)'])),
        'data/sat/paley17.cnf is familyCNF 17 4 (mirror)')
    ex = os.path.join(ROOT, 'SatCert', 'Examples')
    check(lrat2lean(os.path.join(d, 'paley17.cnf'), os.path.join(d, 'paley17.trim.lrat'), 'paleySteps')
          in read(os.path.join(ex, 'Paley17.lean')), 'Paley17.lean holds the packed data/sat/paley17.trim.lrat')
    check(lrat2lean(os.path.join(d, 'paley17_sym.cnf'), os.path.join(d, 'paley17_sym.trim.lrat'), 'symSteps')
          in read(os.path.join(ex, 'Paley17Sym.lean')), 'Paley17Sym.lean holds the packed data/sat/paley17_sym.trim.lrat')
    check(lrat2lean(os.path.join(d, 'paley17.cnf'), os.path.join(d, 'paley17.trim.lrat'), 'pz', '--segments', '500',
                    '--cnf-name', 'F') in read(os.path.join(ex, 'Paley17Seg.lean')),
          'Paley17Seg.lean holds the same proof in segments of 500 hints')


def graph_examples():
    d = os.path.join(ROOT, 'data', 'graphcert')
    for f in sorted(os.listdir(d)):
        if not f.endswith('.json'):
            continue
        rec = json.load(open(os.path.join(d, f)))
        name = f[:-5]
        n, E = graphcert.parse_graph(rec['graph'])
        what = rec['what']
        if what == 'chi':
            cls = graphcert.color_cnf(n, rec['value'] - 1, E, rec['clique'])
        elif what == 'alpha':
            cls = graphcert.indep_cnf(n, rec['value'] + 1, E)
        elif what == 'omega':
            cls = graphcert.clique_cnf(n, rec['value'] + 1, E)
        else:
            m, F = graphcert.parse_graph(rec['target'])
            cls = graphcert.hom_cnf(n, m, E, F)
        cnf = os.path.join(d, rec['cnf'])
        check(same_file(cnf, lambda p: graphcert.write_dimacs(p, cls)), 'data/graphcert/%s regenerated (%s %s)'
              % (rec['cnf'], rec['graph'], what))
        check(lrat2lean(cnf, os.path.join(d, rec['trim_lrat']), 'steps') in read(os.path.join(d, name + '.lean')),
              'data/graphcert/%s.lean holds the packed %s' % (name, rec['trim_lrat']))
    with tempfile.TemporaryDirectory() as td:
        r = subprocess.run([sys.executable, '-I', os.path.join(TOOLS, 'graphcert', 'mkexamples.py'), td],
                           capture_output=True, text=True)
        for ex in ('Petersen', 'Grotzsch'):
            p = os.path.join(td, ex + '.lean')
            check(r.returncode == 0 and os.path.exists(p) and
                  read(p) == read(os.path.join(ROOT, 'GraphCert', 'Examples', ex + '.lean')),
                  'GraphCert/Examples/%s.lean is assembled from data/graphcert' % ex)


CSP = {'k3_siggers4': 'K3Siggers4', 'k3_siggers6': 'K3Siggers6', 'k3k4_olsak': 'K3K4Olsak', 'k3k5_olsak': 'K3K5Olsak',
       'c5k3_olsak': 'C5K3Olsak', 'c202_hm4': 'C202NotHM4', 'c202_sigma_c2pp_c3': 'C202NotSigmaC3'}


def csp_examples():
    for case, mod in CSP.items():
        d = os.path.join(ROOT, 'data', 'csp', case)
        c = csp_cases.get(case)
        rs = json.load(open(os.path.join(d, 'reasons.json')))
        lean = read(os.path.join(ROOT, 'CspPoly', 'Examples', mod + '.lean'))
        check(same_file(os.path.join(d, 'core.cnf'), lambda p: cspenc.write_dimacs(p, c['T'], c['C'], rs)),
              'data/csp/%s/core.cnf is the CNF of reasons.json' % case)
        lean_rs = 'def rs : List Reason := [' + ',\n  '.join(cspenc.lean_reason(r) for r in rs) + ']'
        check(lean_rs in lean, 'CspPoly/Examples/%s.lean lists the reasons of data/csp/%s/reasons.json' % (mod, case))
        check(lrat2lean(os.path.join(d, 'core.cnf'), os.path.join(d, 'core.trim.lrat'), 'steps') in lean,
              'CspPoly/Examples/%s.lean holds the packed data/csp/%s/core.trim.lrat' % (mod, case))


C5 = 'fun a b => (a + 1) % 5 == b || (b + 1) % 5 == a'
S5 = ('fun u v => u != v && ((u / 5 + 5 - v / 5) % 5 ≤ 1 || (v / 5 + 5 - u / 5) % 5 ≤ 1) && '
      '((u % 5 + 5 - v % 5) % 5 ≤ 1 || (v % 5 + 5 - u % 5) % 5 ≤ 1)')
PSD = [('quartic/parrilo_quartic.cert.json', 'Quartic', []), ('worked/amgm2.cert.json', 'AmGm2', []),
       ('amgm/amgm4.cert.json', 'AmGm4', []), ('amgm/amgm3_orthant.cert.json', 'AmGm3Orthant', []),
       ('schur/schur.cert.json', 'Schur', []), ('facial/motzkin_sqrt2.cert.json', 'Motzkin', []),
       ('bernstein/elevation.cert.json', 'Bernstein', []), ('theta/theta_c5.cert.json', 'ThetaC5', ['--theta', C5]),
       ('theta/theta_c5xc5.cert.json', 'ThetaC5xC5', ['--theta', S5])]


def psd_examples():
    for cert, mod, extra in PSD:
        with tempfile.TemporaryDirectory() as td:
            out = os.path.join(td, 'x.lean')
            r = subprocess.run([sys.executable, '-I', os.path.join(TOOLS, 'sos', 'emit_lean.py'),
                                os.path.join(TOOLS, 'sos', 'examples', cert), '-o', out, '--no-lib',
                                '--name', 'PSDCert.Examples.' + mod] + extra, capture_output=True, text=True)
            ok = r.returncode == 0
            if ok:
                body = read(out).strip()
                lean = read(os.path.join(ROOT, 'PSDCert', 'Examples', mod + '.lean'))
                ok = body in lean
            check(ok, 'PSDCert/Examples/%s.lean holds the certificate of tools/sos/examples/%s' % (mod, cert))


def main():
    sat_examples()
    graph_examples()
    csp_examples()
    psd_examples()
    print('\n%d check(s) failed' % len(failures) if failures else '\nall checks passed')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
