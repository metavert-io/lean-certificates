"""certcheck.py -- independent exact re-verification of SOS / PSD certificate JSON.

Uses only Python's fractions.Fraction (no flint, no sympy, no code shared with
sos.py / psd.py / exact.py), so a bug in the generator cannot hide itself here.

  python3 certcheck.py CERT.json                    # auto-detects SOS vs PSD certificate
  python3 certcheck.py CERT.json --spec SPEC.json   # PSD family certificates: also check Q = M0 + sum y_k M_k
                                                # and the spec's linear equalities on y

SOS certificate checks (format of sos.py):
  * every exponent list has len(vars) entries, coefficients are exact rational strings, no zero terms,
    no repeated exponent inside one polynomial
  * per block: Q symmetric N x N, L unit lower triangular N x N, d length N with d >= 0,
    Q == L diag(d) L^T exactly
  * sum_b sum_{g-terms} sum_{i,j} c_g Q_ij x^(e_g+z_i+z_j) + sum_eq lam*h == p  (coefficientwise)
  * support == {exponents of p} U {e_g+z_i+z_j} U {lam-term + h-term}, no duplicates
  * if lhs_multiplier is present: p == lhs_multiplier * p_orig
PSD certificate checks: Q symmetric, L unit lower triangular, d >= 0, Q == L diag(d) L^T.
Exit status 0 = valid, 1 = invalid.
"""
import json
import sys
from fractions import Fraction


class CertError(Exception):
    pass


def _q(s, what):
    if not isinstance(s, str):
        raise CertError("%s: expected a rational string, got %r" % (what, s))
    try:
        return Fraction(s)
    except (ValueError, ZeroDivisionError):
        raise CertError("%s: bad rational %r" % (what, s))


def _exp(e, n, what):
    if not isinstance(e, list) or len(e) != n or not all(isinstance(k, int) and k >= 0 for k in e):
        raise CertError("%s: bad exponent list %r (need %d nonnegative ints)" % (what, e, n))
    return tuple(e)


def _poly(terms, n, what):
    out = {}
    for t in terms:
        if not isinstance(t, list) or len(t) != 2:
            raise CertError("%s: bad term %r" % (what, t))
        c = _q(t[0], what)
        e = _exp(t[1], n, what)
        if c == 0:
            raise CertError("%s: zero coefficient term %r" % (what, t))
        if e in out:
            raise CertError("%s: repeated exponent %r" % (what, list(e)))
        out[e] = c
    return out


def _matrix(rows, n, what):
    if not isinstance(rows, list) or len(rows) != n:
        raise CertError("%s: expected %d rows" % (what, n))
    out = []
    for i, r in enumerate(rows):
        if not isinstance(r, list) or len(r) != n:
            raise CertError("%s: row %d has wrong length" % (what, i))
        out.append([_q(x, "%s[%d]" % (what, i)) for x in r])
    return out


def check_ldl(Q, L, d, what):
    n = len(Q)
    for i in range(n):
        for j in range(n):
            if Q[i][j] != Q[j][i]:
                raise CertError("%s: Q not symmetric at (%d,%d)" % (what, i, j))
            if j > i and L[i][j] != 0:
                raise CertError("%s: L not lower triangular at (%d,%d)" % (what, i, j))
        if L[i][i] != 1:
            raise CertError("%s: L[%d][%d] != 1" % (what, i, i))
        if d[i] < 0:
            raise CertError("%s: d[%d] = %s < 0" % (what, i, d[i]))
    for i in range(n):
        Li = L[i]
        for j in range(i + 1):
            Lj = L[j]
            s = Fraction(0)
            for k in range(j + 1):
                if Li[k] and Lj[k] and d[k]:
                    s += Li[k] * d[k] * Lj[k]
            if s != Q[i][j]:
                raise CertError("%s: Q != L diag(d) L^T at (%d,%d)" % (what, i, j))


def _bits(x):
    return max(abs(x.numerator).bit_length(), x.denominator.bit_length())


def check_sos(cert):
    vars_ = cert["vars"]
    n = len(vars_)
    p = _poly(cert["p"], n, "p")
    total = {}
    support = set(p)
    maxbits = 0

    def add(e, c):
        v = total.get(e, Fraction(0)) + c
        if v == 0:
            total.pop(e, None)
        else:
            total[e] = v

    blocks = cert.get("blocks", [])
    for b, blk in enumerate(blocks):
        w = "block %d" % b
        g = _poly(blk["g"], n, w + ".g")
        z = [_exp(e, n, w + ".z") for e in blk["z"]]
        N = len(z)
        if len(set(z)) != N:
            raise CertError(w + ": repeated monomial in z")
        Q = _matrix(blk["Q"], N, w + ".Q")
        L = _matrix(blk["L"], N, w + ".L")
        if not isinstance(blk["d"], list) or len(blk["d"]) != N:
            raise CertError(w + ": d has wrong length")
        d = [_q(x, w + ".d") for x in blk["d"]]
        check_ldl(Q, L, d, w)
        for row in Q + L:
            for x in row:
                maxbits = max(maxbits, _bits(x))
        for eg, cg in g.items():
            for i in range(N):
                for j in range(N):
                    e = tuple(a + b2 + c for a, b2, c in zip(eg, z[i], z[j]))
                    support.add(e)
                    if Q[i][j]:
                        add(e, cg * Q[i][j])
    for k, eq in enumerate(cert.get("eqs", [])):
        lam = _poly(eq["lam"], n, "eq %d.lam" % k)
        h = _poly(eq["h"], n, "eq %d.h" % k)
        for el, cl in lam.items():
            for eh, ch in h.items():
                e = tuple(a + b2 for a, b2 in zip(el, eh))
                support.add(e)
                add(e, cl * ch)
    if total != p:
        bad = sorted(set(total) ^ set(p) | {e for e in set(total) & set(p) if total[e] != p[e]})
        raise CertError("coefficient identity fails at %d monomials, e.g. %r" % (len(bad), [list(e) for e in bad[:5]]))
    sup = [_exp(e, n, "support") for e in cert["support"]]
    if len(set(sup)) != len(sup):
        raise CertError("support has duplicates")
    if set(sup) != support:
        raise CertError("support mismatch: missing %d, extra %d" % (len(support - set(sup)), len(set(sup) - support)))
    if "lhs_multiplier" in cert or "p_orig" in cert:
        m = _poly(cert["lhs_multiplier"], n, "lhs_multiplier")
        po = _poly(cert["p_orig"], n, "p_orig")
        prod = {}
        for e1, c1 in m.items():
            for e2, c2 in po.items():
                e = tuple(a + b2 for a, b2 in zip(e1, e2))
                prod[e] = prod.get(e, Fraction(0)) + c1 * c2
        prod = {e: c for e, c in prod.items() if c != 0}
        if prod != p:
            raise CertError("p != lhs_multiplier * p_orig")
    return {"ok": True, "blocks": [len(b["z"]) for b in blocks], "support": len(support), "max_bits_Q_L": maxbits}


def _load_spec_matrix(m, n):
    if isinstance(m, dict):
        out = [[Fraction(0)] * n for _ in range(n)]
        for i, j, v in m["entries"]:
            out[i][j] = Fraction(str(v))
            out[j][i] = Fraction(str(v))
        return out
    return [[Fraction(str(x)) for x in row] for row in m]


def check_psd(cert, spec=None):
    Qr = cert["Q"]
    n = len(Qr)
    Q = _matrix(Qr, n, "Q")
    L = _matrix(cert["L"], n, "L")
    if len(cert["d"]) != n:
        raise CertError("d has wrong length")
    d = [_q(x, "d") for x in cert["d"]]
    check_ldl(Q, L, d, "psd")
    res = {"ok": True, "n": n, "min_d": str(min(d)) if d else None}
    if spec is not None and spec.get("mode", "family") == "family":
        y = {k: _q(v, "y") for k, v in cert["y"].items()}
        M = _load_spec_matrix(spec["M0"], n)
        for v in spec["vars"]:
            Mk = _load_spec_matrix(spec["M"][v], n)
            for i in range(n):
                for j in range(n):
                    M[i][j] += y[v] * Mk[i][j]
        if M != Q:
            raise CertError("Q != M0 + sum y_k M_k")
        for eq in spec.get("eqs", []):
            lhs = sum((Fraction(str(c)) * y[v] for v, c in eq["coef"].items()), Fraction(0))
            if lhs != Fraction(str(eq["rhs"])):
                raise CertError("linear equality on y violated: %r" % (eq,))
        res["family_checked"] = True
    return res


def check_file(path, spec_path=None):
    with open(path) as f:
        cert = json.load(f)
    if cert.get("status") == "failed":
        raise CertError("this file records a failed run, not a certificate: %s" % cert.get("error"))
    if "blocks" in cert:
        return check_sos(cert)
    spec = None
    if spec_path:
        with open(spec_path) as f:
            spec = json.load(f)
    return check_psd(cert, spec)


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cert")
    ap.add_argument("--spec")
    a = ap.parse_args()
    try:
        print(json.dumps(check_file(a.cert, a.spec)))
    except (CertError, KeyError) as e:
        print("INVALID: %s" % e)
        sys.exit(1)
