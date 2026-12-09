#!/usr/bin/env python3
"""bernstein.py -- Bernstein (and optional Handelman LP) certificates for polynomials on boxes, emitted in
the SAME certificate JSON as sos.py, so the same Lean checker (PSDCert.checkPsatz) verifies them.

Usage
  python3 bernstein.py SPEC.json -o CERT.json        (or: python3 sos.py SPEC.json ... with "mode": "bernstein")

Spec
  {"mode": "bernstein", "vars": ["x","y"], "p": "...",
   "box": [[0,1],[0,1]],          optional, default unit box; a_i <= x_i <= b_i handled by x_i = a_i + (b_i-a_i) t_i
   "degree": 4 | [4,4],           optional start degree per variable (default deg_{x_i} p)
   "max_degree": 16,              optional: degree elevation stops here (default start + 12)
   "handelman": true,             optional: if Bernstein fails up to max_degree, solve an LP for a Handelman form
   "handelman_degree": 6}         optional total degree for the Handelman LP (default max over start degrees + 4)

Certificate identity (variables x_1..x_n, then y_1..y_n named "<x_i>_c", y_i standing for 1 - x_i):
  p(x) = sum_k c_k x^k y^(D-k) + sum_i lambda_i(x,y) * (x_i + y_i - 1),
  c_k = (tensor Bernstein coefficient b_k) * prod_i binom(D_i, k_i) >= 0, computed exactly.
  blocks: {"g": [["1", k ++ (D-k)]], "z": [[0,...,0]], "Q": [[c_k]], "L": [["1"]], "d": [c_k]} for c_k > 0
  eqs:    {"lam": lambda_i, "h": x_i + y_i - 1}  (lambda_i by exact division, y_i -> 1 - x_i one variable at a time)
  semantics (meta.spec): ineqs x_i >= 0, y_i >= 0, eqs x_i + y_i - 1 = 0; every g is a monomial in them.
General boxes: the certified p is p(a + (b-a) t) on [0,1]^n in variables named like the originals;
meta.box and meta.substitution record this, meta.p_box_orig keeps the untransformed p.
If some coefficient stays negative: report the most negative one, its grid point, the sampled minimum of p
and the subdivision that would be needed (subdivision itself is not implemented).
"""
import argparse
import itertools
import json
import math
import os
import sys
import time

import numpy as np
from flint import fmpq

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exact as X  # noqa: E402
import certcheck  # noqa: E402


class BernsteinError(Exception):
    pass


def log(msg, quiet=False):
    if not quiet:
        print(msg, file=sys.stderr, flush=True)


def substitute_box(spec):
    """returns (vars, p_unit_box dict, p_orig dict, box as fmpq pairs)"""
    import sympy
    from sympy.parsing.sympy_parser import parse_expr, standard_transformations, convert_xor, rationalize
    vars_ = list(spec["vars"])
    n = len(vars_)
    box = spec.get("box") or [[0, 1]] * n
    box = [(X.to_q(str(a)), X.to_q(str(b))) for a, b in box]
    for a, b in box:
        if not a < b:
            raise BernsteinError("empty box side [%s, %s]" % (a, b))
    p_orig = X.parse_poly(spec["p"], vars_)
    syms = [sympy.Symbol(v) for v in vars_]
    expr = parse_expr(str(spec["p"]), local_dict=dict(zip(vars_, syms)),
                      transformations=standard_transformations + (convert_xor, rationalize))
    sub = {s_: sympy.Rational(int(a.p), int(a.q)) + sympy.Rational(int((b - a).p), int((b - a).q)) * s_
           for s_, (a, b) in zip(syms, box)}
    e2 = sympy.expand(expr.xreplace(sub))
    pu = {}
    for mon, c in sympy.Poly(e2, *syms, domain="QQ").terms():
        if c != 0:
            pu[tuple(int(e) for e in mon)] = X.to_q(c)
    return vars_, pu, p_orig, box


def bernstein_coeffs(p, D):
    """tensor Bernstein coefficients b_k of p on [0,1]^n with degrees D: b_k = sum_{a<=k} p_a prod C(k_i,a_i)/C(D_i,a_i)."""
    out = {}
    for k in itertools.product(*[range(Di + 1) for Di in D]):
        s = fmpq(0)
        for a, c in p.items():
            if all(ai <= ki for ai, ki in zip(a, k)):
                f = c
                for ai, ki, Di in zip(a, k, D):
                    f *= fmpq(math.comb(ki, ai), math.comb(Di, ai))
                s += f
        out[k] = s
    return out


def lambdas(p_ext, terms, n):
    """exact lambda_i with p_ext - sum terms = sum lambda_i (x_i + y_i - 1); variables x_0..x_{n-1}, y_0..y_{n-1}."""
    import sympy
    xs = sympy.symbols("x0:%d" % n)
    ys = sympy.symbols("y0:%d" % n)
    gens = list(xs) + list(ys)

    def to_poly(dct):
        return sympy.Poly.from_dict({e: sympy.Rational(int(c.p), int(c.q)) for e, c in dct.items()} or {tuple([0] * 2 * n): 0},
                                    *gens, domain="QQ")
    r = to_poly(p_ext) - to_poly(terms)
    lams = []
    for i in range(n):
        h = sympy.Poly(xs[i] + ys[i] - 1, *gens, domain="QQ")
        rs = sympy.Poly(r.as_expr().subs(ys[i], 1 - xs[i]), *gens, domain="QQ")
        q = (r - rs).exquo(h)
        lams.append({tuple(int(e) for e in mon): X.to_q(c) for mon, c in q.terms() if c != 0})
        r = rs
    if not r.is_zero:
        raise BernsteinError("internal: remainder after substitution is not zero")
    return lams


def build_cert(vars_, pu, coeffs, n, meta, quiet=False):
    """coeffs: {(a, b) exponent pair (each length n): c > 0} with p = sum c x^a (1-x)^b."""
    ext = lambda e: tuple(e) + (0,) * n  # noqa: E731
    p_ext = {ext(e): c for e, c in pu.items()}
    terms = {tuple(a) + tuple(b): c for (a, b), c in coeffs.items() if c != 0}
    lams = lambdas(p_ext, terms, n)
    allvars = list(vars_) + [v + "_c" for v in vars_]
    zero = [0] * (2 * n)
    blocks, support = [], set(p_ext)
    maxnum = maxden = 0
    for e, c in sorted(terms.items(), key=lambda t: X.monokey(t[0])):
        blocks.append({"g": [["1", list(e)]], "z": [zero], "Q": [[X.qstr(c)]], "L": [["1"]], "d": [X.qstr(c)]})
        support.add(e)
        nb, db = X.bitsize(c)
        maxnum, maxden = max(maxnum, nb), max(maxden, db)
    eqs = []
    for i, lam in enumerate(lams):
        if not lam:
            continue
        h = {tuple(1 if j == i else 0 for j in range(2 * n)): fmpq(1),
             tuple(1 if j == n + i else 0 for j in range(2 * n)): fmpq(1),
             tuple(zero): fmpq(-1)}
        for el in lam:
            for eh in h:
                support.add(X.eadd(el, eh))
        for c in lam.values():
            nb, db = X.bitsize(c)
            maxnum, maxden = max(maxnum, nb), max(maxden, db)
        eqs.append({"lam": X.terms_json(lam), "h": X.terms_json(h)})
    cert = {"vars": allvars, "p": X.terms_json(p_ext), "blocks": blocks, "eqs": eqs,
            "support": [list(e) for e in sorted(support, key=X.monokey)]}
    meta.update({"blocks": len(blocks), "support_size": len(support), "max_num_bits": maxnum, "max_den_bits": maxden,
                 "min_coefficient": X.qstr(min(terms.values())) if terms else None,
                 "spec": {"vars": allvars, "p": X.pstr(p_ext, allvars),
                          "ineqs": allvars, "eqs": ["%s + %s_c - 1" % (v, v) for v in vars_],
                          "note": "every block multiplier g is a monomial in the ineqs (x_i >= 0, x_i_c >= 0)"}})
    cert["meta"] = meta
    return cert


def handelman_lp(pu, n, dH, quiet=False):
    """LP: p = sum_{|a|+|b|<=dH} c_ab x^a (1-x)^b, c >= 0; exact vertex recovery. Returns {(a,b): c} or None."""
    from scipy.optimize import linprog
    pairs = [(a, b) for tot in range(dH + 1)
             for ab in itertools.product(range(tot + 1), repeat=2 * n) if sum(ab) == tot
             for a, b in [(ab[:n], ab[n:])]]
    cols = []
    for a, b in pairs:
        poly = {tuple(a): fmpq(1)}
        for i in range(n):
            for _ in range(b[i]):
                poly = X.pmul(poly, {tuple([0] * n): fmpq(1), tuple(1 if j == i else 0 for j in range(n)): fmpq(-1)})
        cols.append(poly)
    rows = sorted(set(pu).union(*[set(c) for c in cols]), key=X.monokey)
    ri = {m: i for i, m in enumerate(rows)}
    A = np.zeros((len(rows), len(cols)))
    for j, c in enumerate(cols):
        for m, v in c.items():
            A[ri[m], j] = float(v)
    rhs = np.array([float(pu.get(m, 0)) for m in rows])
    res = linprog(np.ones(len(cols)), A_eq=A, b_eq=rhs, bounds=(0, None), method="highs")
    if res.status != 0:
        log("Handelman LP (degree %d): %s" % (dH, res.message), quiet)
        return None
    basis = [j for j in range(len(cols)) if res.x[j] > 1e-9]
    # exact solve of the basic subsystem (least squares via normal equations, exact)
    Ab = [[cols[j].get(m, fmpq(0)) for j in basis] for m in rows]
    AtA = [[sum((Ab[r][i] * Ab[r][j] for r in range(len(rows))), fmpq(0)) for j in range(len(basis))] for i in range(len(basis))]
    Atb = [sum((Ab[r][i] * pu.get(rows[r], fmpq(0)) for r in range(len(rows))), fmpq(0)) for i in range(len(basis))]
    try:
        cb = X.solve_exact(AtA, Atb)
    except X.LDLError:
        return None
    for r in range(len(rows)):
        if sum((Ab[r][i] * cb[i] for i in range(len(basis))), fmpq(0)) != pu.get(rows[r], fmpq(0)):
            return None
    if any(c < 0 for c in cb):
        return None
    return {pairs[j]: c for j, c in zip(basis, cb) if c != 0}


def run(spec, quiet=False):
    t0 = time.time()
    vars_, pu, p_orig, box = substitute_box(spec)
    n = len(vars_)
    deg = [max((e[i] for e in pu), default=0) for i in range(n)]
    d0 = spec.get("degree")
    D = [int(d0)] * n if isinstance(d0, (int, str)) else [int(v) for v in d0] if d0 else deg
    D = [max(a, b) for a, b in zip(D, deg)]
    maxd = int(spec.get("max_degree", max(D) + 12))
    unit = all(a == 0 and b == 1 for a, b in box)
    meta = {"tool": "bernstein.py", "mode": "bernstein",
            "box": [[X.qstr(a), X.qstr(b)] for a, b in box],
            "substitution": None if unit else {v: "%s + (%s)*%s" % (X.qstr(a), X.qstr(b - a), v) for v, (a, b) in zip(vars_, box)},
            "p_box_orig": None if unit else X.terms_json(p_orig), "input_spec": spec}
    history = []
    while max(D) <= maxd:
        b = bernstein_coeffs(pu, D)
        neg = {k: v for k, v in b.items() if v < 0}
        if not neg:
            coeffs = {}
            for k, v in b.items():
                if v != 0:
                    c = v
                    for ki, Di in zip(k, D):
                        c *= math.comb(Di, ki)
                    coeffs[(k, tuple(Di - ki for ki, Di in zip(k, D)))] = c
            meta.update({"degree": D, "elevations": history, "time_s": round(time.time() - t0, 4),
                         "min_bernstein_coefficient": X.qstr(min(b.values()))})
            log("Bernstein degree %s: all %d coefficients >= 0" % (D, len(b)), quiet)
            cert = build_cert(vars_, pu, coeffs, n, meta, quiet)
            cert["meta"]["independent_check"] = certcheck.check_sos(json.loads(json.dumps(cert)))
            cert["meta"]["status"] = "ok"
            cert["meta"]["time_s"] = round(time.time() - t0, 4)
            return cert
        kmin = min(neg, key=lambda k: neg[k])
        history.append({"degree": list(D), "negative": len(neg), "most_negative": X.qstr(neg[kmin]),
                        "most_negative_float": X.qfloat(neg[kmin]), "at_index": list(kmin),
                        "grid_point": [X.qstr(fmpq(ki, Di)) for ki, Di in zip(kmin, D)]})
        log("Bernstein degree %s: %d negative coefficients, most negative %.4g at %s" % (
            D, len(neg), X.qfloat(neg[kmin]), list(kmin)), quiet)
        D = [Di + 1 for Di in D]
    if spec.get("handelman"):
        dH = int(spec.get("handelman_degree", max(deg) + 4))
        hc = handelman_lp(pu, n, dH, quiet)
        if hc:
            meta.update({"mode": "handelman", "handelman_degree": dH, "elevations": history})
            cert = build_cert(vars_, pu, hc, n, meta, quiet)
            cert["meta"]["independent_check"] = certcheck.check_sos(json.loads(json.dumps(cert)))
            cert["meta"]["status"] = "ok"
            cert["meta"]["time_s"] = round(time.time() - t0, 4)
            return cert
    # diagnosis: sampled minimum and the subdivision that would be needed
    g = np.linspace(0, 1, 41)
    best = None
    for pt in itertools.product(g, repeat=n) if n <= 3 else []:
        v = sum(float(c) * np.prod([pt[i] ** e[i] for i in range(n)]) for e, c in pu.items())
        if best is None or v < best[0]:
            best = (float(v), [round(float(x), 4) for x in pt])
    last = history[-1] if history else {}
    advice = None
    if best is not None:
        if best[0] < 0:
            advice = "p is negative on the box (sampled %.4g at %s): no certificate exists" % (best[0], best[1])
        else:
            advice = ("p >= 0 on the box (sampled min %.4g at %s) but the Bernstein coefficients near grid point %s stay"
                      " negative up to degree %d; subdivide the box at %s (2^n sub-boxes, certify each) or raise max_degree"
                      % (best[0], best[1], last.get("grid_point"), maxd, best[1]))
    err = BernsteinError("no nonnegative Bernstein form up to degree %d (most negative %s at %s)%s" % (
        maxd, last.get("most_negative"), last.get("at_index"), ("; " + advice) if advice else ""))
    err.diag = {"cause": advice, "elevations": history, "sampled_min": best[0] if best else None}
    raise err


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("spec")
    ap.add_argument("-o", "--out")
    ap.add_argument("-q", "--quiet", action="store_true")
    a = ap.parse_args(argv)
    with open(a.spec) as f:
        spec = json.load(f)
    try:
        cert = run(spec, a.quiet)
    except (BernsteinError, certcheck.CertError) as e:
        print("NO CERTIFICATE: %s" % e, file=sys.stderr)
        if a.out:
            with open(a.out, "w") as f:
                json.dump({"status": "failed", "error": str(e), "diagnostics": getattr(e, "diag", {}), "spec": spec}, f, indent=1)
        return 1
    txt = json.dumps(cert, indent=1)
    if a.out:
        with open(a.out, "w") as f:
            f.write(txt + "\n")
    else:
        print(txt)
    m = cert["meta"]
    log("OK: %s degree %s, blocks=%d eqs=%d support=%d bits num/den=%d/%d time=%.2fs" % (
        m["mode"], m.get("degree", m.get("handelman_degree")), m["blocks"], len(cert["eqs"]), m["support_size"],
        m["max_num_bits"], m["max_den_bits"], m["time_s"]), a.quiet)
    return 0


if __name__ == "__main__":
    sys.exit(main())
