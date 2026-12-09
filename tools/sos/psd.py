#!/usr/bin/env python3
"""psd.py -- exact PSD certificates for rational matrices and affine matrix families.

Usage
  python3 psd.py SPEC.json -o CERT.json [--solver CLARABEL|SCS] [-q]
  (run heavy jobs as: nice -n 10 python3 psd.py ...)

Plain mode    {"mode": "plain", "Q": [[...]]}  -> exact LDL^T of Q (fails loudly if Q is not PSD).

Family mode   M(y) = M0 + sum_k y_k M_k  (symmetric rational n x n matrices)
  {"mode": "family", "n": 5, "vars": ["t","x01",...],
   "M0": MATRIX, "M": {"t": MATRIX, ...},
   "eqs": [{"coef": {"t": "1"}, "rhs": "22361/10000"}],   optional linear equalities on y (kept exactly)
   "objective": {"t": "1"},                              optional: minimise c.y
   "center": true,                                       maximise the min-eigenvalue margin s (M(y) - sI PSD)
                                                         instead of minimising the objective
   "bump": {"var": "t", "max_bump": "1/1000"},           optional: after rounding, add the smallest 2^-k
                                                         (k <= 40 .. 2) to this variable that makes M(y)
                                                         positive definite (for t in t*I - A); bumps above
                                                         max_bump are refused (finer rounding is tried instead)
   "strict": true,                                       require d > 0 (positive definite), default true
   "rounding": ["pow2", 20]}                             optional: force one rounding level
  MATRIX is either a dense list of rows of rationals (strings or ints), or {"entries": [[i, j, v], ...]}
  (symmetric fill, unlisted entries 0).

Pipeline: cvxpy SDP (CLARABEL, fallback SCS) -> round y (2^-k, then limit_denominator(2^k), k escalates)
-> exact minimal-norm projection onto the equalities -> optional bump -> exact LDL^T -> independent
re-verification with certcheck.py (Fractions) including Q == M0 + sum y_k M_k.

Output JSON: {"Q": exact matrix, "L": ..., "d": ..., "y": {var: "p/q"}, "meta": {...}}
(rationals as strings).  Exit status 0 ok, 1 no certificate, 2 bad spec.
"""
import argparse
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


class PSDError(Exception):
    pass


def log(msg, quiet=False):
    if not quiet:
        print(msg, file=sys.stderr, flush=True)


def load_matrix(m, n):
    if isinstance(m, dict):
        out = [[fmpq(0)] * n for _ in range(n)]
        for i, j, v in m["entries"]:
            out[i][j] = X.to_q(str(v))
            out[j][i] = X.to_q(str(v))
        return out
    if len(m) != n or any(len(r) != n for r in m):
        raise ValueError("matrix has wrong shape (need %d x %d)" % (n, n))
    out = [[X.to_q(str(x)) for x in row] for row in m]
    for i in range(n):
        for j in range(i):
            if out[i][j] != out[j][i]:
                raise ValueError("matrix not symmetric at (%d,%d)" % (i, j))
    return out


def stats(Q, L, d):
    maxnum = maxden = 0
    for row in Q + L + [d]:
        for v in row:
            nb, db = X.bitsize(v)
            maxnum, maxden = max(maxnum, nb), max(maxden, db)
    pos = [v for v in d if v > 0]
    mp = min(pos) if pos else None
    qbits = max((max(X.bitsize(v)) for row in Q for v in row), default=0)
    return {"n": len(Q), "nonzeros": sum(1 for r in Q for v in r if v != 0),
            "rank": len(pos), "max_num_bits": maxnum, "max_den_bits": maxden, "max_bits_Q_only": qbits,
            "min_pivot": X.qstr(mp) if mp is not None else None,
            "min_pivot_float": (float(mp.p) / float(mp.q)) if mp is not None else None}


def matstr(M):
    return [[X.qstr(v) for v in row] for row in M]


def plain(spec):
    t0 = time.time()
    Q = [[X.to_q(str(x)) for x in row] for row in spec["Q"]]
    try:
        L, d = X.ldl(Q)
    except X.LDLError as e:
        raise PSDError("matrix is not PSD: %s" % e)
    if spec.get("strict") and any(v == 0 for v in d):
        raise PSDError("matrix is singular (strict requested)")
    cert = {"Q": matstr(Q), "L": matstr(L), "d": [X.qstr(v) for v in d], "y": {},
            "meta": dict(stats(Q, L, d), tool="psd.py", mode="plain", total_time_s=round(time.time() - t0, 4))}
    cert["meta"]["independent_check"] = certcheck.check_psd(json.loads(json.dumps(cert)))
    return cert


def family(spec, solver=None, quiet=False):
    import cvxpy as cp
    t0 = time.time()
    n = int(spec["n"])
    vars_ = list(spec["vars"])
    M0 = load_matrix(spec["M0"], n)
    Mk = [load_matrix(spec["M"][v], n) for v in vars_]
    eqs = spec.get("eqs", [])
    E = [[X.to_q(str(eq["coef"].get(v, 0))) for v in vars_] for eq in eqs]
    f = [X.to_q(str(eq["rhs"])) for eq in eqs]
    obj = spec.get("objective", {})
    c = np.array([float(X.to_q(str(obj.get(v, 0)))) for v in vars_])
    center = bool(spec.get("center", not obj))
    strict = bool(spec.get("strict", True))
    bump = spec.get("bump")
    bvar = vars_.index(bump["var"]) if bump else None

    # --- numerics
    y = cp.Variable(len(vars_))
    Xs = cp.Variable((n, n), symmetric=True)
    M0f = np.array([[float(v) for v in r] for r in M0])
    expr = M0f
    for k in range(len(vars_)):
        Mf = np.array([[float(v) for v in r] for r in Mk[k]])
        expr = expr + y[k] * Mf
    cons = [Xs == expr]
    if eqs:
        Ef = np.array([[float(v) for v in r] for r in E])
        cons.append(Ef @ y == np.array([float(v) for v in f]))
    s = cp.Variable()
    if center:
        cons.append(Xs - s * np.eye(n) >> 0)
        cons.append(s <= 1e3)
        problem = cp.Problem(cp.Maximize(s), cons)
    else:
        cons.append(Xs >> 0)
        problem = cp.Problem(cp.Minimize(c @ y), cons)
    order = [solver] if solver else ["CLARABEL", "SCS"]
    num, used, el = None, None, 0.0
    for sv in order:
        ts = time.time()
        try:
            if sv == "SCS":
                problem.solve(solver="SCS", eps=1e-10, max_iters=200000)
            else:
                problem.solve(solver=sv)
        except Exception as e:
            log("%s failed: %s" % (sv, e), quiet)
            continue
        el = time.time() - ts
        log("%s: status %s, value %s (%.2fs)" % (sv, problem.status, problem.value, el), quiet)
        if problem.status in ("optimal", "optimal_inaccurate") and y.value is not None:
            num, used = np.array(y.value, dtype=float), sv
            break
    if num is None:
        raise PSDError("numerical SDP failed")
    if center and s.value is not None and s.value < -1e-6:
        raise PSDError("maximum margin %.4g < 0: the family has no PSD member satisfying the equalities" % s.value)

    # --- exact
    EEt = None
    if eqs:
        EEt = [[sum((E[i][k] * E[j][k] for k in range(len(vars_))), fmpq(0)) for j in range(len(eqs))]
               for i in range(len(eqs))]

    def build(yq):
        M = [row[:] for row in M0]
        for k, v in enumerate(yq):
            if v != 0:
                Mkk = Mk[k]
                for i in range(n):
                    Mi, Ki = M[i], Mkk[i]
                    for j in range(n):
                        if Ki[j] != 0:
                            Mi[j] += v * Ki[j]
        return M

    if spec.get("rounding"):
        levels = [(spec["rounding"][0], int(spec["rounding"][1]))]
    else:
        levels = [lv for k in [6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 40, 48]
                  for lv in (("pow2", k), ("limit", 2 ** k))]
    tried = []
    for mode, k in levels:
        yq = [X.round_q(v, mode, k) for v in num]
        if eqs:
            res = [f[i] - sum((E[i][j] * yq[j] for j in range(len(vars_))), fmpq(0)) for i in range(len(eqs))]
            if any(v != 0 for v in res):
                x = X.solve_exact(EEt, res)
                yq = [yq[j] + sum((E[i][j] * x[i] for i in range(len(eqs))), fmpq(0)) for j in range(len(vars_))]
        bumps = [fmpq(0)]
        if bvar is not None:
            M = build(yq)
            lam = float(np.linalg.eigvalsh(np.array([[float(v) for v in r] for r in M])).min())
            need = max(0.0, -lam)
            e0 = max(2, min(40, int(math.floor(-math.log2(2 * need + 2.0 ** -40)))))
            bumps = [fmpq(0)] + [fmpq(1, 2 ** e) for e in range(e0, max(e0 - 4, 1), -1)]
            if bump.get("max_bump") is not None:
                cap = X.to_q(str(bump["max_bump"]))
                bumps = [b for b in bumps if b <= cap]
        for b in bumps:
            yb = list(yq)
            if bvar is not None:
                yb[bvar] += b
            M = build(yb)
            try:
                L, d = X.ldl(M)
            except X.LDLError as e:
                nb = max((max(X.bitsize(v)) for v in yb), default=0)
                tried.append("%s(%d) bump %s: y bits %d: %s" % (mode, k, b, nb, e))
                continue
            if strict and any(v == 0 for v in d):
                tried.append("%s(%d) bump %s: singular" % (mode, k, b))
                continue
            log("  rounding %s(%d), bump %s: success" % (mode, k, b), quiet)
            cert = {"Q": matstr(M), "L": matstr(L), "d": [X.qstr(v) for v in d],
                    "y": {v: X.qstr(val) for v, val in zip(vars_, yb)}}
            meta = stats(M, L, d)
            meta.update({"tool": "psd.py", "mode": "family", "solver": used, "solve_time_s": round(el, 4),
                         "numeric_value": float(problem.value), "rounding": "%s(%d)" % (mode, k),
                         "bump": ({"var": bump["var"], "amount": X.qstr(b)} if bvar is not None else None),
                         "rounding_attempts_failed": len(tried), "strict": strict, "spec": spec})
            if obj:
                meta["objective_exact"] = X.qstr(sum((X.to_q(str(obj.get(v, 0))) * yv for v, yv in zip(vars_, yb)), fmpq(0)))
            meta["total_time_s"] = round(time.time() - t0, 4)
            cert["meta"] = meta
            cert["meta"]["independent_check"] = certcheck.check_psd(json.loads(json.dumps(cert)), spec)
            return cert
        log("  rounding %s(%d): fail" % (mode, k), quiet)
    Mnum = np.array([[float(v) for v in r] for r in build([X.to_q(float(v)) for v in num])])
    err = PSDError("no rounding level gave a %s matrix (numerical margin %s; a margin ~0 means the PSD members are"
                   " on the boundary and may all be irrational); last: %s"
                   % ("PD" if strict else "PSD", s.value if center else "n/a", tried[-1] if tried else "-"))
    err.diag = {"n": n, "solver": used, "numeric_value": float(problem.value),
                "margin": (float(s.value) if center and s.value is not None else None),
                "smallest_eigs_numeric": [float("%.3e" % v) for v in np.linalg.eigvalsh(Mnum)[:4]],
                "rounding_attempts": tried,
                "cause": ("margin ~0: the PSD members lie on the boundary and rounding leaves the cone (no rational"
                          " interior point; use a bump variable or relax an equality)" if center and abs(s.value or 0) < 1e-6
                          else "rounding/bump could not restore definiteness at any level")}
    raise err


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("spec")
    ap.add_argument("-o", "--out")
    ap.add_argument("--solver", choices=["CLARABEL", "SCS"])
    ap.add_argument("-q", "--quiet", action="store_true")
    a = ap.parse_args(argv)
    with open(a.spec) as fh:
        spec = json.load(fh)
    try:
        cert = plain(spec) if spec.get("mode") == "plain" else family(spec, a.solver, a.quiet)
    except (PSDError, certcheck.CertError) as e:
        print("NO CERTIFICATE: %s" % e, file=sys.stderr)
        diag = getattr(e, "diag", {})
        if diag:
            print("  likely cause: %s; smallest numerical eigenvalues %s; %d attempts" % (
                diag["cause"], diag["smallest_eigs_numeric"], len(diag["rounding_attempts"])), file=sys.stderr)
        if a.out:
            with open(a.out, "w") as fh:
                json.dump({"status": "failed", "error": str(e), "diagnostics": diag, "spec": spec}, fh, indent=1)
        return 1
    except (ValueError, KeyError) as e:
        print("BAD SPEC: %s" % e, file=sys.stderr)
        return 2
    txt = json.dumps(cert, indent=1)
    if a.out:
        with open(a.out, "w") as fh:
            fh.write(txt + "\n")
    else:
        print(txt)
    m = cert["meta"]
    log("OK: n=%d rank=%d bits num/den=%d/%d (Q only %d) min pivot=%.4g time=%.2fs y=%s" % (
        m["n"], m["rank"], m["max_num_bits"], m["max_den_bits"], m["max_bits_Q_only"], m["min_pivot_float"] or 0.0,
        m["total_time_s"],
        {k: v for k, v in list(cert["y"].items())[:4]}), a.quiet)
    return 0


if __name__ == "__main__":
    sys.exit(main())
