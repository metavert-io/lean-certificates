#!/usr/bin/env python3
"""gen_theta_specs.py -- write psd.py specs for Lovasz theta dual certificates.

  python3 gen_theta_specs.py            # writes the *.spec.json files next to this script

Dual formulation: theta(G) <= t whenever t*I - A is PSD for a symmetric A with A_ii = 1,
A_ij = 1 for non-adjacent i != j, A_ij free on edges.  Then alpha(G) <= theta(G) <= t.
Family: M(t, x) = t*I - A(x) = M0 + t*I + sum_e x_e * M_e with
  M0 = -(I + non-adjacency matrix), M_e = -(E_ij + E_ji) (or the sum over an edge orbit).

Specs written:
  theta_c5.spec.json         C5, one variable per edge, t fixed to 22361/10000 (> sqrt 5), maximise margin
  theta_c5xc5.spec.json      C5 strong-product C5 (25 vertices), symmetry-reduced to two edge orbits
                             (x: exactly one coordinate differs by +-1, y: both differ by +-1); minimise t,
                             then bump t by the smallest 2^-k (<= 1/100) making t*I - A positive definite
                             (a cap of 1/10000 gives t = 5+1/16384 but 241-bit entries instead of 81).
  theta_c5xc5_full.spec.json the same without symmetry reduction: one variable per edge (100 edges).
Vertex (a,b) of C5 x C5 has index 5a+b; (a,b)~(a',b') iff distinct and a-a', b-b' in {-1,0,1} mod 5.
"""
import itertools
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def entries_matrix(pairs_vals, n):
    return {"entries": [[i, j, v] for (i, j), v in pairs_vals]}


def theta_family(n, edges, edge_groups, extra=None):
    adj = set()
    for i, j in edges:
        adj.add((min(i, j), max(i, j)))
    M0 = []
    for i in range(n):
        for j in range(i, n):
            if i == j or (i, j) not in adj:
                M0.append(((i, j), "-1"))
    spec = {"mode": "family", "n": n, "vars": ["t"] + [name for name, _ in edge_groups],
            "M0": entries_matrix(M0, n),
            "M": {"t": entries_matrix([((i, i), "1") for i in range(n)], n)}}
    for name, group in edge_groups:
        spec["M"][name] = entries_matrix([((min(i, j), max(i, j)), "-1") for i, j in group], n)
    spec["meta_graph"] = {"n": n, "edges": sorted([list(e) for e in adj])}
    if extra:
        spec.update(extra)
    return spec


def c5():
    edges = [(i, (i + 1) % 5) for i in range(5)]
    groups = [("x%d%d" % (min(i, j), max(i, j)), [(i, j)]) for i, j in edges]
    return theta_family(5, edges, groups, {
        "comment": "Lovasz theta dual for C5: 22361/10000*I - A PSD proves theta(C5) <= 2.2361, so alpha(C5) <= 2",
        "eqs": [{"coef": {"t": "1"}, "rhs": "22361/10000"}],
        "center": True})


def c5xc5_edges():
    near = {0, 1, 4}
    E1, E2 = [], []
    for a, b, a2, b2 in itertools.product(range(5), repeat=4):
        i, j = 5 * a + b, 5 * a2 + b2
        if i >= j:
            continue
        da, db = (a2 - a) % 5, (b2 - b) % 5
        if da in near and db in near:
            (E1 if (da == 0 or db == 0) else E2).append((i, j))
    return E1, E2


def c5xc5_sym():
    E1, E2 = c5xc5_edges()
    return theta_family(25, E1 + E2, [("x", E1), ("y", E2)], {
        "comment": "Lovasz theta dual for C5 strong-product C5 (theta = 5), symmetry-reduced (two edge orbits). "
                   "No rational A with t = 5 exists (the symmetric optimum x = 1 - 5*sqrt5/(2+phi) is irrational), "
                   "so t is bumped slightly above 5; t < 6 still proves alpha <= 5.",
        "objective": {"t": "1"}, "center": False, "bump": {"var": "t", "max_bump": "1/100"}})


def c5xc5_full():
    E1, E2 = c5xc5_edges()
    groups = [("e%d_%d" % (i, j), [(i, j)]) for i, j in sorted(E1 + E2)]
    return theta_family(25, E1 + E2, groups, {
        "comment": "Lovasz theta dual for C5 strong-product C5, one variable per edge (no symmetry reduction).",
        "objective": {"t": "1"}, "center": False, "bump": {"var": "t", "max_bump": "1/100"}})


if __name__ == "__main__":
    for name, spec in [("theta_c5", c5()), ("theta_c5xc5", c5xc5_sym()), ("theta_c5xc5_full", c5xc5_full())]:
        with open(os.path.join(HERE, name + ".spec.json"), "w") as f:
            json.dump(spec, f, indent=1)
        print("wrote", name, "vars:", len(spec["vars"]))
