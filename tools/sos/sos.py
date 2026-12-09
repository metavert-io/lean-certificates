#!/usr/bin/env python3
"""sos.py -- Positivstellensatz / SOS certificates with exact rational output (checked later in Lean).

Usage
  python3 sos.py SPEC.json -o CERT.json [--solver CLARABEL|SCS] [-q]
  (run heavy jobs as: nice -n 10 python3 sos.py ...)

Spec (JSON)
  vars            ["a","b","c"]
  p               "a*(a-b)*(a-c) + ..."      sympy-parsable polynomial
  ineqs           ["a","b","c"]              g_i >= 0                       (default [])
  eqs             ["x^2+y^2-1"]              h_j = 0                        (default [])
  products        false | true | k           also use products of up to k distinct ineqs as multipliers
  degree          4                          certificate degree d (every sigma*g and lambda*h has degree <= d,
                                             or exactly d when homogeneous)
  homogeneous     true/false                 bases of exact degree (d - deg g)/2; multipliers with odd
                                             d - deg g are skipped
  lhs_multiplier  "a+b+c"   (optional)       certify m*p instead of p
  zeros           [[1,1,1],[1,1,0]] | "auto" rational points where m*p vanishes (must satisfy eqs and ineqs).
                                             "auto" searches small integer points; the same search runs by
                                             itself when the margin comes out ~0 and no zeros were given.
                                             At such a point x0 every block with g(x0) > 0 must have
                                             z(x0) in ker Q; the Gram matrix is parametrised as Q = W R W^T
                                             with W an exact integer basis of the orthogonal complement
                                             (facial reduction), so R can be strictly positive definite.
  newton          true (default)             half-Newton-polytope + diagonal pruning of z (plain SOS only)
  facial_reduction true (default)            when the margin is ~0 (and zeros did not fix it): take the numerical
                                             kernel of each Gram block (eigen-gap), recover it exactly (RREF +
                                             continued fractions; if it is irrational, LLL integer relations give
                                             the largest rational face orthogonal to it), check the restricted
                                             coefficient system exactly, re-solve; up to 3 rounds
  mode            "bernstein"                box constraints by Bernstein / Handelman LP instead (see bernstein.py)
  rounding        optional ["pow2", 20] or ["limit", 1000] to force one rounding level

Identity certified:  m*p = sum_b sigma_b * g_b + sum_j lambda_j * h_j,  sigma_b = z_b^T Q_b z_b,
g_0 = 1, g_b in {ineqs, products of ineqs}, lambda_j free polynomials.

Pipeline
  1. bases, coefficient-matching linear system A u = c (u = upper triangles of all R_b, lambda coefficients)
  2. cvxpy SDP: maximise t s.t. A u = c, R_b - t I PSD, sum trace R_b <= cap (CLARABEL, fallback SCS)
  3. round u to rationals (denominator 2^k, then limit_denominator(2^k); k escalates), project exactly onto
     {A u = c} in the Frobenius metric (Peyrl-Parrilo; per connected component of the monomial graph;
     a single plain SOS block decouples per monomial), Q_b = W_b R_b W_b^T, exact LDL^T of every Q_b
  4. drop zero rows/columns and zero blocks, re-run LDL^T, write JSON, re-verify independently with
     certcheck.py (Fractions only).

Certificate JSON: see the format notes in certcheck.py; rationals are strings ("3/4", "-5", "0").
meta.status = "ok", meta.diagnostics = solves, auto zeros, facial-reduction rounds, final eigenvalues.
On failure -o writes {"status": "failed", "error", "cause", "diagnostics": {degree, per-block N / face dim /
numerical rank / smallest eigenvalues, every solve with its margin, every rounding level with the projected
numerator/denominator bits and the LDL outcome}, "spec"}; the same summary goes to stderr.  The cause is one
of: infeasible SDP (margin < 0), singular face (margin ~0, rounding breaks it; "pivot does not shrink" means
the face has no rational interior), LDL negative pivot despite a positive margin, inconsistent exact system.
Exit status: 0 certificate written, 1 no certificate found, 2 bad spec.
"""
import argparse
import itertools
import json
import os
import sys
import time

import numpy as np
import scipy.sparse as sp
from flint import fmpq

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exact as X  # noqa: E402
import certcheck  # noqa: E402


class SOSError(Exception):
    pass


def log(msg, quiet=False):
    if not quiet:
        print(msg, file=sys.stderr, flush=True)


# ----------------------------------------------------------------------------- monomial bases

def monos_deg(n, d):
    if d < 0:
        return []
    out = []

    def rec(i, rem, cur):
        if i == n - 1:
            out.append(tuple(cur + [rem]))
            return
        for e in range(rem, -1, -1):
            rec(i + 1, rem - e, cur + [e])
    if n == 0:
        return [()] if d == 0 else []
    rec(0, d, [])
    return out


def monos_upto(n, d):
    out = []
    for k in range(0, d + 1):
        out.extend(monos_deg(n, k))
    return out


def newton_filter(z, supp):
    """keep alpha with 2*alpha in conv(supp) (LP feasibility, HiGHS)."""
    from scipy.optimize import linprog
    S = np.array(sorted(supp), dtype=float)
    sset = set(supp)
    lo, hi = S.min(0), S.max(0)
    keep = []
    for a in z:
        t = 2 * np.array(a, dtype=float)
        if np.any(t < lo - 1e-9) or np.any(t > hi + 1e-9):
            continue
        if tuple(2 * x for x in a) in sset:
            keep.append(a)
            continue
        A_eq = np.vstack([S.T, np.ones(len(S))])
        b_eq = np.concatenate([t, [1.0]])
        res = linprog(np.zeros(len(S)), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        if res.status == 0:
            keep.append(a)
    return keep


def diag_prune(z, supp):
    """drop alpha when 2*alpha is not in supp and is not z_i + z_j for distinct basis elements."""
    z = list(z)
    sset = set(supp)
    while True:
        sums = set()
        for i in range(len(z)):
            for j in range(i + 1, len(z)):
                sums.add(X.eadd(z[i], z[j]))
        drop = [a for a in z if tuple(2 * x for x in a) not in sset and tuple(2 * x for x in a) not in sums]
        if not drop:
            return z
        z = [a for a in z if a not in set(drop)]


# ----------------------------------------------------------------------------- automatic zeros

def find_zeros(mp, ineqs, eqs, n, hom, limit=200):
    """small integer points (grid {-2..2}^n for n <= 5, {-1,0,1}^n for n <= 9) where m*p vanishes,
    every eq vanishes and every ineq is >= 0.  Homogeneous: one representative per projective point."""
    import math as _m
    if n <= 5:
        vals = range(-2, 3)
    elif n <= 9:
        vals = range(-1, 2)
    else:
        return []
    out, seen = [], set()
    for pt in itertools.product(vals, repeat=n):
        if hom:
            if not any(pt):
                continue
            g = 0
            for v in pt:
                g = _m.gcd(g, abs(v))
            sgn = 1 if next(v for v in pt if v) > 0 else -1
            pt = tuple(sgn * v // g for v in pt)
            if pt in seen:
                continue
            seen.add(pt)
        q = [fmpq(v) for v in pt]
        if X.peval(mp, q) != 0:
            continue
        if any(X.peval(h, q) != 0 for h in eqs):
            continue
        if any(X.peval(g_, q) < 0 for g_ in ineqs):
            continue
        out.append(list(pt))
        if len(out) >= limit:
            break
    return out


# ----------------------------------------------------------------------------- problem construction

def build(spec, quiet=False):
    vars_ = list(spec["vars"])
    n = len(vars_)

    def P(s):
        return X.parse_poly(s, vars_)

    p = P(spec["p"])
    m = P(spec["lhs_multiplier"]) if spec.get("lhs_multiplier") else None
    mp = X.pmul(m, p) if m is not None else dict(p)
    if not mp:
        raise SOSError("p is identically zero")
    ineq_src = list(spec.get("ineqs", []))
    ineqs = [P(s) for s in ineq_src]
    eq_src = list(spec.get("eqs", []))
    eqs = [P(s) for s in eq_src]
    d = int(spec["degree"])
    hom = bool(spec.get("homogeneous", False))
    if hom and not X.is_homogeneous(mp, d):
        raise SOSError("homogeneous=true but m*p is not homogeneous of degree %d" % d)
    if X.pdeg(mp) > d:
        raise SOSError("deg(m*p) = %d exceeds the certificate degree %d" % (X.pdeg(mp), d))

    products = spec.get("products", False)
    maxord = len(ineqs) if products is True else (int(products) if products else 1)
    one = {tuple([0] * n): fmpq(1)}
    mults = [(one, "1")]
    seen = {tuple(sorted(one.items()))}
    for size in range(1, maxord + 1):
        for sub in itertools.combinations(range(len(ineqs)), size):
            g = one
            for i in sub:
                g = X.pmul(g, ineqs[i])
            key = tuple(sorted(g.items()))
            if key in seen or not g:
                continue
            seen.add(key)
            mults.append((g, "*".join("(%s)" % ineq_src[i] for i in sub)))

    blocks = []
    skipped = []
    for g, label in mults:
        dg = X.pdeg(g)
        if hom:
            if d - dg < 0 or (d - dg) % 2:
                skipped.append(label)
                continue
            z = monos_deg(n, (d - dg) // 2)
        else:
            if d - dg < 0:
                skipped.append(label)
                continue
            z = monos_upto(n, (d - dg) // 2)
        blocks.append({"g": g, "label": label, "z": z, "kernel": []})

    eqblocks = []
    for h, label in zip(eqs, eq_src):
        dh = X.pdeg(h)
        basis = monos_deg(n, d - dh) if hom else monos_upto(n, d - dh)
        if basis:
            eqblocks.append({"h": h, "label": label, "basis": basis})

    plain = len(blocks) == 1 and blocks[0]["label"] == "1" and not eqblocks
    if plain and spec.get("newton", True):
        z0 = blocks[0]["z"]
        z1 = diag_prune(newton_filter(z0, list(mp)), list(mp))
        log("newton/diagonal pruning: %d -> %d monomials" % (len(z0), len(z1)), quiet)
        blocks[0]["z"] = z1

    # zeros -> kernel vectors -> facial reduction
    zspec = spec.get("zeros", [])
    if zspec == "auto":
        zspec = find_zeros(mp, ineqs, eqs, n, hom)
        log("auto zeros: %d found %s" % (len(zspec), zspec[:12]), quiet)
    zeros = [[X.to_q(v) for v in pt] for pt in zspec]
    for pt in zeros:
        if len(pt) != n:
            raise SOSError("zero %r has wrong length" % (pt,))
        if X.peval(mp, pt) != 0:
            raise SOSError("m*p does not vanish at the given zero %s" % [str(v) for v in pt])
        for h, lab in zip(eqs, eq_src):
            if X.peval(h, pt) != 0:
                raise SOSError("zero %s does not satisfy eq %s" % ([str(v) for v in pt], lab))
        for B in blocks:
            gv = X.peval(B["g"], pt)
            if gv < 0:
                raise SOSError("zero %s violates multiplier %s >= 0" % ([str(v) for v in pt], B["label"]))
            if gv > 0:
                B["kernel"].append([X.mono_eval(e, pt) for e in B["z"]])
    live = []
    for B in blocks:
        N = len(B["z"])
        if B["kernel"]:
            W = X.nullspace_cols(B["kernel"], N)
            B["W"] = W
            B["r"] = len(W)
        else:
            B["W"] = None
            B["r"] = N
        if B["r"] == 0 or N == 0:
            log("block %s is forced to zero" % B["label"], quiet)
            continue
        live.append(B)
    blocks = live
    prob = {"vars": vars_, "n": n, "p": p, "m": m, "mp": mp, "d": d, "hom": hom,
            "blocks": blocks, "eqblocks": eqblocks, "skipped": skipped, "zeros": zeros}
    assemble(prob)
    return prob


def assemble(prob):
    """(re)build the coefficient-matching system A u = rhs from the blocks' bases z and face bases W."""
    blocks, eqblocks, mp = prob["blocks"], prob["eqblocks"], prob["mp"]
    cols, weights, owners = [], [], []
    for bi, B in enumerate(blocks):
        z, g, W, r = B["z"], B["g"], B["W"], B["r"]
        B["uidx"] = {}
        if W is None:
            for i in range(r):
                for j in range(i, r):
                    f = 1 if i == j else 2
                    col = {}
                    for eg, cg in g.items():
                        mu = X.eadd(eg, z[i], z[j])
                        col[mu] = col.get(mu, fmpq(0)) + f * cg
                    B["uidx"][(i, j)] = len(cols)
                    cols.append({k: v for k, v in col.items() if v != 0})
                    weights.append(fmpq(f))
                    owners.append(("R", bi, i, j))
        else:
            ys = [{z[i]: w[i] for i in range(len(z)) if w[i] != 0} for w in W]
            ygs = [X.pmul(y, g) for y in ys]
            for k in range(r):
                for l in range(k, r):
                    f = 1 if k == l else 2
                    col = X.pscale(X.pmul(ygs[k], ys[l]), f)
                    B["uidx"][(k, l)] = len(cols)
                    cols.append(col)
                    weights.append(fmpq(f))
                    owners.append(("R", bi, k, l))
    for ej, E in enumerate(eqblocks):
        E["uidx"] = []
        for beta in E["basis"]:
            col = {}
            for eh, ch in E["h"].items():
                mu = X.eadd(beta, eh)
                col[mu] = col.get(mu, fmpq(0)) + ch
            E["uidx"].append(len(cols))
            cols.append({k: v for k, v in col.items() if v != 0})
            weights.append(fmpq(1))
            owners.append(("lam", ej, len(E["uidx"]) - 1, None))

    rowset = set(mp)
    for col in cols:
        rowset.update(col)
    rows = sorted(rowset, key=X.monokey)
    rowidx = {mu: i for i, mu in enumerate(rows)}
    touched = set()
    for col in cols:
        touched.update(col)
    for mu in mp:
        if mu not in touched:
            raise SOSError("monomial %r of m*p cannot be produced by any multiplier/basis: no certificate of this shape" % (list(mu),))
    colsI = [[(rowidx[mu], a) for mu, a in col.items()] for col in cols]
    rhs = [mp.get(mu, fmpq(0)) for mu in rows]
    prob.update(cols=colsI, weights=weights, owners=owners, rows=rows, rhs=rhs)
    return prob


# ----------------------------------------------------------------------------- numerical SDP

def solve_numeric(prob, solver=None, quiet=False, diag=None, stage="initial"):
    import cvxpy as cp
    rows, cols = prob["rows"], prob["cols"]
    nr = len(rows)
    c = np.array([float(v) for v in prob["rhs"]])
    scale = float(np.max(np.abs(c))) or 1.0
    c = c / scale
    t = cp.Variable()
    terms, cons, Rvars = [], [], []
    for B in prob["blocks"]:
        r = B["r"]
        R = cp.Variable((r, r), symmetric=True)
        Rvars.append(R)
        data, ri, ci = [], [], []
        for (k, l), u in B["uidx"].items():
            for row, a in cols[u]:
                ri.append(row)
                ci.append(k + l * r)
                data.append(float(a))
        Ab = sp.csr_matrix((data, (ri, ci)), shape=(nr, r * r))
        terms.append(Ab @ cp.vec(R, order="F"))
        if r == 1:
            cons.append(R[0, 0] >= t)
        else:
            cons.append(R - t * np.eye(r) >> 0)
    lamvars = []
    for E in prob["eqblocks"]:
        lv = cp.Variable(len(E["uidx"]))
        lamvars.append(lv)
        data, ri, ci = [], [], []
        for k, u in enumerate(E["uidx"]):
            for row, a in cols[u]:
                ri.append(row)
                ci.append(k)
                data.append(float(a))
        terms.append(sp.csr_matrix((data, (ri, ci)), shape=(nr, len(E["uidx"]))) @ lv)
    cons.append(sum(terms) == c)
    cap = 100.0 * (sum(B["r"] for B in prob["blocks"]) + 1)
    cons.append(sum(cp.trace(R) for R in Rvars) <= cap)
    pr = cp.Problem(cp.Maximize(t), cons)
    order = [solver] if solver else ["CLARABEL", "SCS"]
    last = None
    for s in order:
        t0 = time.time()
        try:
            if s == "SCS":
                pr.solve(solver="SCS", eps=1e-10, max_iters=200000)
            else:
                pr.solve(solver=s)
        except Exception as e:  # solver failure -> try the next one
            last = "%s failed: %s" % (s, e)
            log(last, quiet)
            if diag is not None:
                diag.setdefault("solves", []).append({"stage": stage, "solver": s, "status": "error: %s" % str(e)[:200]})
            continue
        el = time.time() - t0
        log("%s: status %s, margin t = %s (%.2fs)" % (s, pr.status, t.value, el), quiet)
        if diag is not None:
            diag.setdefault("solves", []).append({
                "stage": stage, "solver": s, "status": pr.status, "time_s": round(el, 4),
                "margin": (float(t.value) * scale if t.value is not None else None),
                "blocks_face_dim": [B["r"] for B in prob["blocks"]]})
        if pr.status in ("optimal", "optimal_inaccurate") and t.value is not None:
            Rs = [scale * 0.5 * (R.value + R.value.T) for R in Rvars]
            lams = [scale * lv.value for lv in lamvars]
            return {"solver": s, "status": pr.status, "time": el, "t": float(t.value) * scale,
                    "R": Rs, "lam": lams}
        last = "%s status %s" % (s, pr.status)
    raise SOSError("numerical SDP failed (%s)" % last)


# ----------------------------------------------------------------------------- exact projection

class Projector:
    """Frobenius-metric projection onto {u : A u = rhs}, per connected component of the row graph."""

    def __init__(self, cols, weights, nrows):
        self.cols, self.weights, self.nr = cols, weights, nrows
        parent = list(range(nrows))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        for col in cols:
            if len(col) > 1:
                r0 = find(col[0][0])
                for row, _ in col[1:]:
                    r1 = find(row)
                    if r1 != r0:
                        parent[r1] = r0
        comps = {}
        for i in range(nrows):
            comps.setdefault(find(i), []).append(i)
        self.comps = list(comps.values())
        # Gram matrix M = A D^-1 A^T, stored sparsely
        M = {}
        for col, w in zip(cols, weights):
            for (ra, a) in col:
                for (rb, b) in col:
                    M[(ra, rb)] = M.get((ra, rb), fmpq(0)) + a * b / w
        self.M = M

    def project(self, u0, rhs):
        res = list(rhs)
        for e, col in enumerate(self.cols):
            ue = u0[e]
            if ue != 0:
                for row, a in col:
                    res[row] -= a * ue
        x = [fmpq(0)] * self.nr
        for comp in self.comps:
            if all(res[i] == 0 for i in comp):
                continue
            if len(comp) == 1:
                i = comp[0]
                mii = self.M.get((i, i), fmpq(0))
                if mii == 0:
                    raise X.LDLError("monomial row %d cannot be matched" % i)
                x[i] = res[i] / mii
                continue
            loc = {i: k for k, i in enumerate(comp)}
            Mloc = [[self.M.get((i, j), fmpq(0)) for j in comp] for i in comp]
            xs = X.solve_exact(Mloc, [res[i] for i in comp])
            for i, v in zip(comp, xs):
                x[i] = v
            del loc
        u = list(u0)
        for e, (col, w) in enumerate(zip(self.cols, self.weights)):
            s = fmpq(0)
            for row, a in col:
                if x[row] != 0:
                    s += a * x[row]
            if s != 0:
                u[e] += s / w
        # exactness check of the linear system
        chk = list(rhs)
        for e, col in enumerate(self.cols):
            if u[e] != 0:
                for row, a in col:
                    chk[row] -= a * u[e]
        if any(v != 0 for v in chk):
            raise X.LDLError("projection did not satisfy the linear system (inconsistent system)")
        return u


def rounding_levels(forced=None):
    if forced:
        return [(forced[0], int(forced[1]))]
    lv = []
    for k in [4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40, 48, 56]:
        lv.append(("pow2", k))
        lv.append(("limit", 2 ** k))
    return lv


def gram_of(B, Rexact):
    """Q = W R W^T (exact)."""
    if B["W"] is None:
        return Rexact
    N, r = len(B["z"]), B["r"]
    Wm = X.mat([[B["W"][k][i] for k in range(r)] for i in range(N)])
    Qm = Wm * X.mat(Rexact) * Wm.transpose()
    return X.unmat(Qm)


def exactify(prob, num, forced=None, quiet=False, diag=None):
    blocks, eqblocks = prob["blocks"], prob["eqblocks"]
    proj = Projector(prob["cols"], prob["weights"], len(prob["rows"]))
    nu = len(prob["cols"])
    vals = [0.0] * nu
    for bi, B in enumerate(blocks):
        Rn = num["R"][bi]
        for (k, l), u in B["uidx"].items():
            vals[u] = float(Rn[k, l])
    for ej, E in enumerate(eqblocks):
        for k, u in enumerate(E["uidx"]):
            vals[u] = float(num["lam"][ej][k])
    tried = []
    attempts = []
    if diag is not None:
        diag["rounding"] = attempts
    for mode, k in rounding_levels(forced):
        u0 = [X.round_q(v, mode, k) for v in vals]
        rec = {"rounding": "%s(%d)" % (mode, k)}
        attempts.append(rec)
        try:
            u = proj.project(u0, prob["rhs"])
        except X.LDLError as e:
            rec["outcome"] = "inconsistent linear system: %s" % e
            tried.append("%s %d: %s" % (mode, k, e))
            log("  rounding %s(%d): fail (%s)" % (mode, k, str(e)[:80]), quiet)
            continue
        nb = db = 0
        for v in u:
            a_, b_ = X.bitsize(v)
            nb, db = max(nb, a_), max(db, b_)
        rec["max_num_bits"], rec["max_den_bits"] = nb, db
        try:
            grams = []
            for B in blocks:
                r = B["r"]
                R = [[fmpq(0)] * r for _ in range(r)]
                for (a, b), idx in B["uidx"].items():
                    R[a][b] = u[idx]
                    R[b][a] = u[idx]
                Q = gram_of(B, R)
                try:
                    L, d = X.ldl(Q)
                except X.LDLError as e:
                    raise X.LDLError("block %s: %s" % (B["label"], e))
                grams.append((Q, L, d))
        except X.LDLError as e:
            rec["outcome"] = str(e)[:300]
            tried.append("%s %d: %s" % (mode, k, e))
            log("  rounding %s(%d): fail (%s)" % (mode, k, str(e)[:80]), quiet)
            continue
        rec["outcome"] = "ok"
        lams = []
        for E in eqblocks:
            lam = {}
            for beta, idx in zip(E["basis"], E["uidx"]):
                if u[idx] != 0:
                    lam[beta] = u[idx]
            lams.append(lam)
        log("  rounding %s(%d): success" % (mode, k), quiet)
        return {"rounding": [mode, k], "grams": grams, "lams": lams, "tried": tried}
    raise SOSError("no rounding level gave a PSD certificate (margin t = %.3g). Last: %s"
                   % (num["t"], tried[-1] if tried else "-"))


# ----------------------------------------------------------------------------- numerical facial reduction

def kernel_dim(ev, lam_ref, rel=1e-6, min_gap=1e3):
    """number of numerically-zero eigenvalues (ev ascending): below rel*lam_ref and separated from the
    next eigenvalue (or from lam_ref if the whole block is ~0) by a factor >= min_gap."""
    ev = np.sort(np.asarray(ev, dtype=float))
    floor = 1e-14 * lam_ref
    best, best_ratio = 0, 0.0
    for i in range(len(ev)):
        if ev[i] > rel * lam_ref:
            break
        nxt = ev[i + 1] if i + 1 < len(ev) else lam_ref
        ratio = nxt / max(abs(ev[i]), floor)
        if ratio >= min_gap and ratio > best_ratio:
            best, best_ratio = i + 1, ratio
    return best


DENS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 30, 32, 50, 64, 100, 128, 256, 1000, 1024, 10000)


def rationalize_subspace(K, dens=DENS, tol=1e-3):
    """K: k x r array whose rows span a subspace.  Column-pivoted QR picks k pivot columns, the reduced
    row echelon form B = K[:,P]^-1 K is rounded entrywise with limit_denominator(D) for growing D and
    accepted when the error is <= min(tol, 1/(10 D^2)) (so a match is not a Dirichlet accident; degenerate
    SDPs are only accurate to ~sqrt(solver tolerance), hence the loose tol).  False positives are caught
    later: the restricted system must be exactly consistent and the re-solved margin must not drop.
    Returns (k exact rows (fmpq), D, error) or (None, None, None)."""
    import scipy.linalg as sla
    from fractions import Fraction
    k, r = K.shape
    _, _, piv = sla.qr(K, pivoting=True)
    P = sorted(int(i) for i in piv[:k])
    B = np.linalg.solve(K[:, P], K)
    scale = max(1.0, float(np.abs(B).max()))
    for D in dens:
        rows, err = [], 0.0
        for i in range(k):
            row = []
            for j in range(r):
                if j in P:
                    q = Fraction(1 if P.index(j) == i else 0)
                else:
                    q = Fraction(float(B[i, j])).limit_denominator(D)
                err = max(err, abs(float(q) - float(B[i, j])))
                row.append(fmpq(q.numerator, q.denominator))
            rows.append(row)
        if err <= min(tol * scale, 1.0 / (10.0 * D * D)):
            return rows, D, err
    return None, None, None


def lll_face(K, C):
    """Largest rational subspace orthogonal to the numerical kernel rows K (k x r): integer relations w
    with K w ~ 0, found by LLL on the lattice rows (e_j | round(C*K[:,j])).  Works when the kernel itself
    is irrational (e.g. spanned by z(x0) for an algebraic zero x0).  Returns a list of primitive
    independent integer vectors (fmpq) or []."""
    from flint import fmpz_mat
    k, r = K.shape
    rows = [[1 if i == j else 0 for i in range(r)] + [int(round(C * K[i, j])) for i in range(k)] for j in range(r)]
    Lr = fmpz_mat(rows).lll()
    rels = []
    for i in range(Lr.nrows()):
        w = [int(Lr[i, j]) for j in range(r)]
        nw = max(abs(x) for x in w)
        if nw == 0 or nw > 10 ** 6:
            continue
        # LLL's spurious short vectors have |K w|/|w| ~ 1/C; true relations sit at the solver noise level
        res = float(np.abs(K @ np.array(w, dtype=float)).max()) / nw
        if res <= 0.1 / C:
            rels.append([fmpq(x) for x in w])
    if not rels:
        return []
    R, rank = X.mat(rels).rref()
    return [X.primitive([R[i, j] for j in range(r)]) for i in range(rank)]


def numeric_facial_reduction(prob, num, diag, quiet=False):
    """Detect numerical kernels of the Gram blocks, recover exact rational kernels, restrict
    Q = W R W^T to the complement, and check the restricted coefficient system exactly."""
    Rs = num["R"]
    if not Rs:
        return None
    lam_ref = max(float(np.linalg.eigvalsh(R).max()) for R in Rs)
    if lam_ref <= 0:
        return None
    info, newblocks, changed = [], [], False
    for B, R in zip(prob["blocks"], Rs):
        ev, V = np.linalg.eigh(R)
        k = kernel_dim(ev, lam_ref)
        ent = {"g": B["label"], "face_dim": B["r"], "smallest_eigs": [float("%.3e" % v) for v in ev[:4]],
               "kernel_dim": k}
        info.append(ent)
        if k == 0:
            newblocks.append(B)
            continue
        if k == B["r"]:
            ent["result"] = "block numerically zero: dropped"
            changed = True
            continue
        Kq, D, err = rationalize_subspace(V[:, :k].T)
        if Kq is not None:
            W2 = X.nullspace_cols(Kq, B["r"])
            how = "kernel recovered exactly (denominators <= %d, fit error %.1e)" % (D, err)
        else:
            # irrational kernel: restrict to the largest rational subspace orthogonal to it (LLL relations),
            # trying increasing scales C and keeping the first exactly-consistent restriction
            W2, how = None, None
            for C in (1e2, 1e3, 1e4, 1e5, 1e6):
                cand = lll_face(V[:, :k].T, C)
                if not cand or len(cand) >= B["r"]:
                    continue
                Btry = dict(B, W=cand if B["W"] is None else B["W"], r=len(cand))
                if B["W"] is not None:
                    N_ = len(B["z"])
                    Btry["W"] = [X.primitive([sum((w2[j] * B["W"][j][i] for j in range(B["r"])), fmpq(0))
                                              for i in range(N_)]) for w2 in cand]
                trial = dict(prob, blocks=[Btry if Bo is B else Bo for Bo in prob["blocks"]])
                try:
                    assemble(trial)
                    Projector(trial["cols"], trial["weights"], len(trial["rows"])).project(
                        [fmpq(0)] * len(trial["cols"]), trial["rhs"])
                except (X.LDLError, SOSError):
                    continue
                W2, how = cand, "kernel not rational; LLL integer relations (scale %.0e) give a rational face" % C
                break
            if W2 is None:
                ent["result"] = "kernel not rational and no consistent LLL face found"
                newblocks.append(B)
                continue
        N = len(B["z"])
        if B["W"] is None:
            Wn = [X.primitive(w) for w in W2]
        else:
            Wn = [X.primitive([sum((w2[j] * B["W"][j][i] for j in range(B["r"])), fmpq(0)) for i in range(N)])
                  for w2 in W2]
        ent["result"] = "reduced %d -> %d: %s" % (B["r"], len(Wn), how)
        ent["face_basis"] = [[X.qstr(v) for v in w] for w in Wn]
        newblocks.append(dict(B, W=Wn, r=len(Wn)))
        changed = True
    diag.setdefault("facial_reduction", []).append(info)
    for e in info:
        log("  facial reduction %s: kernel dim %d, %s" % (e["g"], e["kernel_dim"], e.get("result", "unchanged")), quiet)
    if not changed:
        return None
    prob2 = dict(prob, blocks=newblocks)
    try:
        assemble(prob2)
        Projector(prob2["cols"], prob2["weights"], len(prob2["rows"])).project(
            [fmpq(0)] * len(prob2["cols"]), prob2["rhs"])
    except (X.LDLError, SOSError) as e:
        info.append({"result": "restricted coefficient system is inconsistent, reduction rejected: %s" % e})
        log("  facial reduction rejected: %s" % e, quiet)
        return None
    return prob2


def eigen_info(prob, num):
    out = []
    Rs = num.get("R") or []
    lam_ref = max([float(np.linalg.eigvalsh(R).max()) for R in Rs] + [1e-300])
    for B, R in zip(prob["blocks"], Rs):
        ev = np.linalg.eigvalsh(R)
        out.append({"g": B["label"], "N": len(B["z"]), "face_dim": B["r"],
                    "numerical_rank": int(np.sum(ev > 1e-7 * lam_ref)),
                    "smallest_eigs": [float("%.3e" % v) for v in ev[:4]]})
    return out


def classify_failure(diag):
    tol = diag.get("tol", 1e-6)
    solves = [s for s in diag.get("solves", []) if s.get("margin") is not None]
    if not solves:
        return "numerical SDP failed (solver errors / status %s)" % [s.get("status") for s in diag.get("solves", [])]
    t = solves[-1]["margin"]
    if t < -tol:
        return ("infeasible SDP: the best margin t* = %.3g < 0, i.e. no PSD Gram matrices exist for this degree,"
                " basis and multiplier set (raise the degree, add multipliers/products or an lhs_multiplier)" % t)
    rr = diag.get("rounding", [])
    if abs(t) <= tol:
        fr = diag.get("facial_reduction")
        piv = []
        for a_ in rr:
            o = a_.get("outcome", "")
            if "negative pivot" in o:
                try:
                    piv.append(abs(float(o.split("negative pivot")[1].split()[0])))
                except ValueError:
                    pass
        stuck = len(piv) >= 6 and max(piv[-6:]) <= 2 * min(piv[-6:])
        if stuck:
            return ("singular face: margin t ~ 0 and the most negative pivot does not shrink with finer rounding"
                    " (~%.1e at the last levels), so the numerical point itself sits on a face with no rational"
                    " interior (facial reduction: %s). Supply zeros / a smaller basis; the minimal face may be"
                    " irrational." % (piv[-1], "%d round(s)" % len(fr) if fr else "not possible"))
        return ("singular face: margin t ~ 0, every feasible Gram matrix is singular and rounding breaks the face"
                " (%s). Supply zeros, or the minimal face may be irrational." %
                ("numerical facial reduction ran %d round(s) without reaching an interior point" % len(fr)
                 if fr else "no facial reduction was possible"))
    if rr and all(a.get("outcome", "").startswith("inconsistent") for a in rr):
        return "exact coefficient system inconsistent in this basis (numerically feasible only approximately)"
    return ("LDL negative pivot at every rounding level although the margin t = %.3g > 0: the margin is too small"
            " for the solver accuracy / projection correction (try a tighter solver or a smaller basis)" % t)


# ----------------------------------------------------------------------------- certificate

def prune_block(z, Q):
    keep = [i for i in range(len(z)) if Q[i][i] != 0]
    z2 = [z[i] for i in keep]
    Q2 = [[Q[i][j] for j in keep] for i in keep]
    return z2, Q2


def make_cert(prob, num, ex, spec, t_total):
    n = prob["n"]
    cert = {"vars": prob["vars"], "p": X.terms_json(prob["mp"])}
    if prob["m"] is not None:
        cert["p_orig"] = X.terms_json(prob["p"])
        cert["lhs_multiplier"] = X.terms_json(prob["m"])
    blocks_out, meta_blocks = [], []
    support = set(prob["mp"])
    maxnum = maxden = 0
    qbits = 0
    minpiv = None
    for B, (Q, L, d) in zip(prob["blocks"], ex["grams"]):
        z, Q = prune_block(B["z"], Q)
        if not z:
            continue
        L, d = X.ldl(Q)
        for row in Q:
            for v in row:
                qbits = max(qbits, *X.bitsize(v))
        for row in Q + L:
            for v in row:
                nb, db = X.bitsize(v)
                maxnum, maxden = max(maxnum, nb), max(maxden, db)
        for v in d:
            nb, db = X.bitsize(v)
            maxnum, maxden = max(maxnum, nb), max(maxden, db)
            if v > 0 and (minpiv is None or v < minpiv):
                minpiv = v
        for eg in B["g"]:
            for zi in z:
                for zj in z:
                    support.add(X.eadd(eg, zi, zj))
        N = len(z)
        blocks_out.append({
            "g": X.terms_json(B["g"]),
            "z": [list(e) for e in z],
            "Q": [[X.qstr(v) for v in row] for row in Q],
            "L": [[X.qstr(v) for v in row] for row in L],
            "d": [X.qstr(v) for v in d],
        })
        meta_blocks.append({"g": B["label"], "N": N, "N_before_pruning": len(B["z"]), "face_dim": B["r"],
                            "nonzeros": sum(1 for row in Q for v in row if v != 0),
                            "rank": sum(1 for v in d if v > 0)})
    eqs_out = []
    for E, lam in zip(prob["eqblocks"], ex["lams"]):
        if not lam:
            continue
        for el in lam:
            for eh in E["h"]:
                support.add(X.eadd(el, eh))
        for v in lam.values():
            nb, db = X.bitsize(v)
            maxnum, maxden = max(maxnum, nb), max(maxden, db)
        eqs_out.append({"lam": X.terms_json(lam), "h": X.terms_json(E["h"])})
    cert["blocks"] = blocks_out
    cert["eqs"] = eqs_out
    cert["support"] = [list(e) for e in sorted(support, key=X.monokey)]
    cert["meta"] = {
        "tool": "sos.py",
        "solver": num["solver"], "solver_status": num["status"], "solve_time_s": round(num["time"], 4),
        "total_time_s": round(t_total, 4),
        "margin_t": num["t"],
        "rounding": "%s(%d)" % tuple(ex["rounding"]),
        "rounding_attempts_failed": len(ex["tried"]),
        "blocks": meta_blocks,
        "skipped_multipliers": prob["skipped"],
        "support_size": len(support),
        "max_num_bits": maxnum, "max_den_bits": maxden,
        "max_bits_Q_only": qbits,
        "min_pivot": X.qstr(minpiv) if minpiv is not None else None,
        "min_pivot_float": float(minpiv.p) / float(minpiv.q) if minpiv is not None else None,
        "degree": prob["d"], "homogeneous": prob["hom"],
        "zeros_used": [[X.qstr(v) for v in pt] for pt in prob["zeros"]],
        "spec": spec,
    }
    return cert


def run(spec, solver=None, quiet=False):
    """certificate dict on success; on failure raises SOSError with .diag (diagnostics dict)."""
    if spec.get("mode") == "bernstein":
        import bernstein
        try:
            return bernstein.run(spec, quiet=quiet)
        except bernstein.BernsteinError as e:
            err = SOSError(str(e))
            err.diag = getattr(e, "diag", {})
            raise err
    diag = {"degree": spec.get("degree"), "homogeneous": bool(spec.get("homogeneous", False))}
    try:
        return _run(spec, solver, quiet, diag)
    except SOSError as e:
        diag.setdefault("cause", classify_failure(diag))
        e.diag = diag
        raise


def _run(spec, solver, quiet, diag):
    t0 = time.time()
    prob = build(spec, quiet)
    diag["blocks"] = [{"g": B["label"], "N": len(B["z"]), "face_dim": B["r"]} for B in prob["blocks"]]
    log("blocks: %s; eq multipliers: %d; unknowns %d; monomials %d" % (
        ", ".join("%s[N=%d,r=%d]" % (B["label"], len(B["z"]), B["r"]) for B in prob["blocks"]),
        len(prob["eqblocks"]), len(prob["cols"]), len(prob["rows"])), quiet)
    if not prob["blocks"] and not prob["eqblocks"]:
        raise SOSError("all multipliers are forced to zero: no certificate of this shape")
    num = solve_numeric(prob, solver, quiet, diag, "initial")
    tol = 1e-6 * max(1.0, max(abs(float(v)) for v in prob["rhs"]))
    diag["tol"] = tol
    if -tol <= num["t"] <= tol and not spec.get("zeros"):
        log("margin ~0 and no zeros given: searching small integer zeros for facial reduction", quiet)
        prob2 = build(dict(spec, zeros="auto"), quiet)
        diag["auto_zeros"] = [[X.qstr(v) for v in pt] for pt in prob2["zeros"]]
        if prob2["zeros"] and (prob2["blocks"] or prob2["eqblocks"]):
            try:
                num2 = solve_numeric(prob2, solver, quiet, diag, "auto zeros")
                if num2["t"] > num["t"]:
                    prob, num = prob2, num2
            except SOSError as e:
                log("auto-zero re-solve failed: %s" % e, quiet)
    if -tol <= num["t"] <= tol and spec.get("facial_reduction", True):
        for it in range(3):
            log("margin ~0: numerical facial reduction round %d" % (it + 1), quiet)
            prob2 = numeric_facial_reduction(prob, num, diag, quiet)
            if prob2 is None or not (prob2["blocks"] or prob2["eqblocks"]):
                break
            try:
                num2 = solve_numeric(prob2, solver, quiet, diag, "facial reduction %d" % (it + 1))
            except SOSError as e:
                log("facial-reduction re-solve failed: %s" % e, quiet)
                break
            if num2["t"] < num["t"] - tol:
                diag["facial_reduction"][-1].append({"result": "reduction made the SDP infeasible (margin %.3g): rejected" % num2["t"]})
                break
            prob, num = prob2, num2
            if num["t"] > tol:
                break
    diag["eigen"] = eigen_info(prob, num)
    diag["blocks_final"] = [{"g": B["label"], "N": len(B["z"]), "face_dim": B["r"]} for B in prob["blocks"]]
    if num["t"] < -tol:
        raise SOSError("maximum margin t* = %.4g < 0: no PSD Gram matrices of this shape exist (numerically);"
                       " no certificate with these multipliers/degree" % num["t"])
    if num["t"] <= tol:
        log("warning: margin t = %.3g ~ 0 (boundary solution; supply zeros for facial reduction?)" % num["t"], quiet)
    ex = exactify(prob, num, spec.get("rounding"), quiet, diag)
    cert = make_cert(prob, num, ex, spec, time.time() - t0)
    chk = certcheck.check_sos(json.loads(json.dumps(cert)))
    cert["meta"]["independent_check"] = chk
    cert["meta"]["status"] = "ok"
    cert["meta"]["diagnostics"] = {k: v for k, v in diag.items() if k != "rounding"}
    cert["meta"]["total_time_s"] = round(time.time() - t0, 4)
    return cert


def print_diag(diag):
    if not diag:
        return
    w = lambda m: print("  " + m, file=sys.stderr)  # noqa: E731
    w("degree %s, homogeneous %s" % (diag.get("degree"), diag.get("homogeneous")))
    for b in diag.get("eigen") or diag.get("blocks", []):
        w("block %-14s N=%-3s face dim=%-3s numerical rank=%-3s smallest eigs=%s" % (
            b["g"], b["N"], b["face_dim"], b.get("numerical_rank", "-"), b.get("smallest_eigs", "-")))
    for s_ in diag.get("solves", []):
        w("solve [%s] %s: %s, margin %s" % (s_["stage"], s_["solver"], s_["status"], s_.get("margin")))
    rr = diag.get("rounding", [])
    if rr:
        w("rounding levels tried: %d" % len(rr))
        for a_ in rr:
            w("  %-14s bits num/den %s/%s  %s" % (a_["rounding"], a_.get("max_num_bits", "-"),
                                                 a_.get("max_den_bits", "-"), a_.get("outcome", "")[:90]))
    w("likely cause: %s" % diag.get("cause"))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("spec")
    ap.add_argument("-o", "--out")
    ap.add_argument("--solver", choices=["CLARABEL", "SCS"])
    ap.add_argument("-q", "--quiet", action="store_true")
    a = ap.parse_args(argv)
    with open(a.spec) as f:
        spec = json.load(f)
    try:
        cert = run(spec, a.solver, a.quiet)
    except (SOSError, certcheck.CertError) as e:
        diag = getattr(e, "diag", {})
        print("NO CERTIFICATE: %s" % e, file=sys.stderr)
        print_diag(diag)
        if a.out:
            with open(a.out, "w") as f:
                json.dump({"status": "failed", "error": str(e), "cause": diag.get("cause"),
                           "diagnostics": diag, "spec": spec}, f, indent=1)
                f.write("\n")
        return 1
    except (ValueError, KeyError) as e:
        print("BAD SPEC: %s" % e, file=sys.stderr)
        return 2
    txt = json.dumps(cert, indent=1)
    if a.out:
        with open(a.out, "w") as f:
            f.write(txt + "\n")
    else:
        print(txt)
    mb = cert["meta"]
    if mb.get("tool") == "bernstein.py":
        log("OK: %s degree %s, blocks=%d eqs=%d support=%d bits num/den=%d/%d time=%.2fs" % (
            mb["mode"], mb.get("degree", mb.get("handelman_degree")), mb["blocks"], len(cert["eqs"]),
            mb["support_size"], mb["max_num_bits"], mb["max_den_bits"], mb["time_s"]), a.quiet)
        return 0
    log("OK: blocks N=%s support=%d bits num/den=%d/%d (Q only %d) min pivot=%.4g rounding=%s time=%.2fs" % (
        [b["N"] for b in mb["blocks"]], mb["support_size"], mb["max_num_bits"], mb["max_den_bits"],
        mb["max_bits_Q_only"], mb["min_pivot_float"] or 0.0, mb["rounding"], mb["total_time_s"]), a.quiet)
    return 0


if __name__ == "__main__":
    sys.exit(main())
