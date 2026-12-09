#!/usr/bin/env python3
"""choldd.py -- approximate-Cholesky certificates with a diagonally dominant remainder (PSDCert.checkCholDDZ).

Exact LDL^T makes the rationals grow with the matrix size (pivots are ratios of leading minors: a 36x36
Gram matrix with 8-bit entries gives ~1100-bit pivots), which slows both elaboration of the literals and
the kernel check. For a positive definite Q this module instead finds a short dyadic matrix R
(entries k / 2^s) with E = Q - R R^T diagonally dominant (sum_{j != i} |E_ij| <= E_ii, checked exactly),
which PSDCert.checkCholDDZ accepts (it rescales Q and R to integers and runs the n^3 part in integer
arithmetic; PSDCert.checkCholDD is the same check over Q). Measured kernel time for n x n: 0.7 s (20),
2.1 s (30), 6.3 s (45), 16.5 s (60), against 3.0 / 6.4 / 20.5 / 48.6 s for exact LDL^T. Singular Q (tight
certificates) still need exact LDL^T, after facial reduction to the positive definite face.

Usage
  python3 choldd.py CERT.json -o CERT_CHOL.json      convert every Gram block (sos.py output) or the matrix
                                                  (psd.py output) to R form; blocks that fail keep LDL^T
Library
  chol_dd(Q) -> (R, s) or None, Q a list of lists of Fraction (exact, symmetric).
Output format: same JSON, with "L" replaced by the rows of R (row i has i+1 entries) and "d": [] for
every converted block (the Lean side reads d = [] as "L is a Cholesky factor": PSDCert.Block.ok, psdOK,
checkTheta; emit_lean.py --psd writes checkCholDDZ directly).
"""
import argparse
import json
import sys
from fractions import Fraction as F

import numpy as np


def dd_ok(Q, R):
    n = len(Q)
    for i in range(n):
        Ri = R[i]
        E = []
        for j in range(n):
            Rj = R[j]
            m = min(len(Ri), len(Rj))
            E.append(Q[i][j] - sum(Ri[k] * Rj[k] for k in range(m)))
        off = sum(abs(E[j]) for j in range(n) if j != i)
        if off > E[i]:
            return False
    return True


def chol_dd(Q, bits_list=(10, 14, 18, 22, 26, 32, 40, 52)):
    n = len(Q)
    Qf = np.array([[float(x) for x in r] for r in Q])
    w = np.linalg.eigvalsh(Qf)
    lam = float(w[0])
    if lam <= 1e-12 * max(1.0, float(w[-1])):
        return None
    for frac in (0.5, 0.25, 0.75):
        try:
            C = np.linalg.cholesky(Qf - frac * lam * np.eye(n))
        except np.linalg.LinAlgError:
            continue
        for s in bits_list:
            sc = 2 ** s
            R = [[F(int(round(C[i][k] * sc)), sc) for k in range(i + 1)] for i in range(n)]
            if dd_ok(Q, R):
                return R, s
    return None


def fstr(x):
    return str(x.numerator) if x.denominator == 1 else '%d/%d' % (x.numerator, x.denominator)


def convert_matrix(obj):
    Q = [[F(x) for x in r] for r in obj['Q']]
    res = chol_dd(Q)
    if res is None:
        return False, None
    R, s = res
    obj['L'] = [[fstr(x) for x in r] for r in R]
    obj['d'] = []
    return True, s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('-o', '--out', required=True)
    a = ap.parse_args()
    c = json.load(open(a.cert))
    info = []
    if 'blocks' in c:
        for b in c['blocks']:
            ok, s = convert_matrix(b)
            info.append({'N': len(b['Q']), 'chol': ok, 'bits': s})
    else:
        ok, s = convert_matrix(c)
        info.append({'N': len(c['Q']), 'chol': ok, 'bits': s})
    c.setdefault('meta', {})['choldd'] = info
    json.dump(c, open(a.out, 'w'), indent=1)
    print(json.dumps(info))
    if not any(x['chol'] for x in info):
        sys.exit(1)


if __name__ == '__main__':
    main()
