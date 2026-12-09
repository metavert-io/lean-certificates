#!/usr/bin/env python3
"""Tests for tools/sat/symcheck_cnf.py (synthetic fixtures only, written to test/symcheck/).

Run:  python3 test_symcheck.py                 (plain asserts; needs networkx, python-sat, and CaDiCaL on PATH
                                               or in $CADICAL)
  or  python3 -m pytest test_symcheck.py       (if pytest is installed)
"""
import itertools
import json
import os
import random
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SATDIR = os.path.dirname(HERE)
sys.dont_write_bytecode = True          # no __pycache__ next to the tool
sys.path.insert(0, SATDIR)
import symcheck_cnf as sc  # noqa: E402

FIX = os.path.join(HERE, "symcheck")
TOOL = os.path.join(SATDIR, "symcheck_cnf.py")
CADICAL = os.environ.get("CADICAL") or shutil.which("cadical") or "cadical"
os.makedirs(FIX, exist_ok=True)


# ----------------------------------------------------------------------------- helpers

def fx(name):
    return os.path.join(FIX, name)


def write_cnf(path, nv, tagged, mode="ctag", names=None):
    """tagged: list of (tag, clause). mode 'ctag' writes `c tag` lines, 'fam' a .fam sidecar."""
    with open(path, "w") as f:
        f.write("c synthetic test fixture (test_symcheck.py)\n")
        f.write(f"p cnf {nv} {len(tagged)}\n")
        cur = None
        for tag, c in tagged:
            if mode == "ctag" and tag != cur:
                f.write(f"c tag {tag}\n")
                cur = tag
            f.write(" ".join(map(str, list(c) + [0])) + "\n")
    for ext in (".fam", ".names"):
        if os.path.exists(path + ext):
            os.remove(path + ext)
    if mode == "fam":
        with open(path + ".fam", "w") as f:
            f.write("".join(t + "\n" for t, _ in tagged))
    if names:
        with open(path + ".names", "w") as f:
            f.write("".join(n + "\n" for n in names))
    return path


def php(P, H):
    v = lambda i, j: i * H + j + 1  # noqa: E731
    cls = [("atleast", [v(i, j) for j in range(H)]) for i in range(P)]
    for j in range(H):
        for a in range(P):
            for b in range(a + 1, P):
                cls.append(("amo", [-v(a, j), -v(b, j)]))
    names = [f"p{i}h{j}" for i in range(P) for j in range(H)]
    return P * H, cls, names


PETERSEN = ([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] +
            [(5 + i, 5 + (i + 2) % 5) for i in range(5)])


def petersen_cnf(k):
    """Independent set of size >= k in the Petersen graph: tag 'nonedge' on x_1..x_10 plus a
    sequential counter 'at least k of x_1..x_10' tagged 'cnt' (s_{i,j} = at least j of x_1..x_i)."""
    n = 10
    s = lambda i, j: n + (i - 1) * k + j  # noqa: E731
    cls = [("nonedge", [-(u + 1), -(w + 1)]) for u, w in PETERSEN]
    for i in range(1, n + 1):
        for j in range(1, min(i, k) + 1):
            prev = [s(i - 1, j)] if i - 1 >= j else []          # s_{i-1,j} is FALSE when i-1 < j
            cls.append(("cnt", [-s(i, j), i] + prev))             # s_ij -> s_{i-1,j} or x_i
            if j >= 2:
                cls.append(("cnt", [-s(i, j)] + prev + [s(i - 1, j - 1)]))  # s_ij -> s_{i-1,j} or s_{i-1,j-1}
    cls.append(("cnt", [s(n, k)]))
    return n + n * k, cls


def cadical_sat(path):
    """True if SAT, False if UNSAT; checks the 's' line AND the exit code agree."""
    p = subprocess.run(["nice", "-n", "10", CADICAL, "-q", path], capture_output=True, text=True)
    status = [l for l in p.stdout.splitlines() if l.startswith("s ")]
    assert status, p.stdout + p.stderr
    if status[0] == "s SATISFIABLE":
        assert p.returncode == 10
        return True
    assert status[0] == "s UNSATISFIABLE" and p.returncode == 20, (status, p.returncode)
    return False


def read_clauses(path):
    c = sc.read_cnf(path, sidecars=False)
    return c.nv, c.clauses


def regenerate_and_compare(report, input_path, emitted_path):
    """What the Lean side does: input clauses unchanged, then lex_chain(order, img, ebase) per chain."""
    nv, inp = read_clauses(input_path)
    nv2, out = read_clauses(emitted_path)
    assert out[:len(inp)] == inp
    vs = report["order"]["vars"]
    ebase = nv + 1
    expected = []
    for ch in report["chains"]:
        assert ch["ebase"] == ebase
        img = {int(k): w for k, w in report["generators"][ch["generator"]]["img"].items()}
        cls, ebase = sc.lex_chain(vs, {v: img.get(v, v) for v in vs}, ebase)
        assert len(cls) == ch["clauses"]
        expected.extend(cls)
    assert out[len(inp):] == expected
    assert nv2 == ebase - 1 == report["output"]["nv"]
    assert sc.sha256_file(emitted_path) == report["output"]["sha256"]


def run_tool(cnf, *opts, tag=None):
    tag = tag or os.path.basename(cnf)[:-4]
    argv = [cnf, "--quiet", "--emit-cnf", fx(tag + ".sb.cnf"), "--emit-json", fx(tag + ".json")] + list(opts)
    rep = sc.main(argv)
    with open(fx(tag + ".json")) as f:
        assert json.load(f)["input"]["sha256"] == rep["input"]["sha256"]
    return rep, fx(tag + ".sb.cnf")


def apply_assignment(x, img):
    """(x o pi): the value at v is the value of literal img[v] under x (x: dict var -> bool)."""
    def val(l):
        return x[l] if l > 0 else not x[-l]
    return {v: val(img.get(v, v)) for v in x}


def satisfies(x, clauses):
    return all(any((x[l] if l > 0 else not x[-l]) for l in c) for c in clauses)


# ----------------------------------------------------------------------------- 1. pigeonhole

def test_php54_unsat_php44_sat():
    nv, cls, names = php(5, 4)
    path = write_cnf(fx("php54.cnf"), nv, cls, names=names)
    rep, out = run_tool(path)
    assert rep["group"]["order"] == "2880", rep["group"]
    assert rep["group"]["verified_order"] == "2880"
    assert rep["group"]["rejected"] == 0 and rep["generators"]
    assert all(g["verified"] for g in rep["generators"])
    assert len(rep["chains"]) == len(rep["generators"])
    assert rep["cohorts"] == [list(range(1, 21))]
    assert rep["interchangeable"]["cohorts"] == []          # no single transposition p_ij <-> p_kl is a symmetry
    assert "names" in rep and rep["names"]["1"] == "p0h0"
    regenerate_and_compare(rep, path, out)
    assert cadical_sat(path) is False
    assert cadical_sat(out) is False

    nv, cls, names = php(4, 4)
    path = write_cnf(fx("php44.cnf"), nv, cls)
    rep, out = run_tool(path)
    assert rep["group"]["order"] == "576" and rep["group"]["verified_order"] == "576"
    regenerate_and_compare(rep, path, out)
    assert cadical_sat(out) is True


# ----------------------------------------------------------------------------- 2. Petersen + counter

def petersen_run(k, extra=()):
    nv, cls = petersen_cnf(k)
    path = write_cnf(fx(f"petersen_k{k}.cnf"), nv, cls, mode="fam")
    rep, out = run_tool(path, "--families", "nonedge", "--primary", "1-10", "--counted", "1-10",
                        "--split-cert", fx(f"petersen_k{k}.split.json"), *extra)
    return path, rep, out


def test_petersen_counter():
    for k, sat in ((5, False), (4, True)):
        path, rep, out = petersen_run(k)
        assert rep["input"]["tags"].endswith(".fam")
        assert rep["group"]["order"] == "120", rep["group"]
        assert rep["group"]["verified_order"] == "120"
        assert rep["group"]["rejected"] == 0
        assert rep["cohorts"] == [list(range(1, 11))]
        assert rep["selection"]["counted"] == "1-10"
        regenerate_and_compare(rep, path, out)
        assert cadical_sat(path) is sat
        assert cadical_sat(out) is sat, f"k={k}: chains changed satisfiability"
        ids = [o["id"] for o in rep["obligations"]]
        assert "O2:cnt" in ids and "O4" in ids and "O1" in ids and "O3" in ids
        o2 = rep["obligations"][ids.index("O2:cnt")]
        assert "cnt" in o2["statement"] and "invariant" in o2["statement"]
        assert "not all" in o2["tool_check"]               # counter aux variables are not symmetric
        assert rep["obligations"][ids.index("O4")]["tool_check"].startswith("passed")
        ex = rep["selection"]["excluded_families"]
        assert ex[0]["family"] == "cnt" and ex[0]["primary_vars"] == 10 and ex[0]["counted_vars_only"]
        # rule C2: no obligation claims coverage from matching counts
        o3 = rep["obligations"][ids.index("O3")]["statement"]
        assert "lex-leader theorem" in o3 and "never inferred from matching counts" in o3


# ----------------------------------------------------------------------------- 3. exact chain format

def test_lex_chain_exact():
    # generator (1 2), fixes 3: the fixed variable's C1 is a tautology and is dropped
    cls, nxt = sc.lex_chain([1, 2, 3], {1: 2, 2: 1, 3: 3}, 10)
    assert cls == [[-1, 2], [-1, -2, 10], [1, 2, 10],
                   [1, -2, -10], [-1, -2, -10, 11], [1, 2, -10, 11]], cls
    assert nxt == 12
    # phase flip at the top, then a swap: x1 <= -x1 forces x1 false; C2/C3 at q=0 are tautologies
    cls, nxt = sc.lex_chain([1, 2, 3], {1: -1, 2: 3, 3: 2}, 5)
    assert cls == [[-1], [-2, 3, -5], [-2, -3, -5, 6], [2, 3, -5, 6], [2, -3, -6]], cls
    assert nxt == 7
    # edge cases: one variable (no aux), empty order
    assert sc.lex_chain([4], {4: 5}, 9) == ([[-4, 5]], 9)
    assert sc.lex_chain([], {}, 9) == ([], 9)
    # the CLI with --allow-negation: exactly-one-of-{1,2} has the flip x -> -x
    path = write_cnf(fx("xor2.cnf"), 3, [("a", [1, 2]), ("a", [-1, -2]), ("b", [3, 1, 2])])
    rep0, _ = run_tool(path, "--families", "a", "--primary", "1-2", tag="xor2_pos")
    assert rep0["group"]["order"] == "2"
    rep, out = run_tool(path, "--families", "a", "--primary", "1-2", "--allow-negation",
                        "--split-cert", fx("xor2_neg.split.json"), tag="xor2_neg")
    assert rep["group"]["order"] == "4" and rep["group"]["verified_order"] == "4"
    assert any(w < 0 for g in rep["generators"] for w in g["img"].values())
    assert "O2:b" in [o["id"] for o in rep["obligations"]]
    regenerate_and_compare(rep, path, out)
    assert cadical_sat(out) is True
    with open(fx("xor2_neg.split.json")) as f:
        cert = json.load(f)
    assert cert["orbit_kind"] == "positive literals" and cert["rep"] == [1] and cert["sym"][2][1] == 2
    # --order, --max-chain and --gens shape the chains as stated
    nv, cls, _ = php(4, 3)
    path = write_cnf(fx("php43.cnf"), nv, cls)
    rep, out = run_tool(path, "--order", "12-1", "--max-chain", "5", "--gens", "1,0")
    assert rep["order"]["vars"] == [12, 11, 10, 9, 8]
    assert [c["generator"] for c in rep["chains"]] == [1, 0]
    assert [c["ebase"] for c in rep["chains"]] == [13, 17] and all(c["aux_vars"] == 4 for c in rep["chains"])
    regenerate_and_compare(rep, path, out)
    assert cadical_sat(out) is False


# ----------------------------------------------------------------------------- 4. brute-force soundness

def lex_leq(x, y, vs):
    for v in vs:
        if x[v] != y[v]:
            return (not x[v]) and y[v]
    return True


def chain_satisfiable(x, cls, aux):
    """Is there an assignment of the aux variables satisfying the chain clauses, given x?"""
    for bits in itertools.product((False, True), repeat=len(aux)):
        y = dict(x)
        y.update(zip(aux, bits))
        if satisfies(y, cls):
            return True
    return False


def group_closure(gens, nv):
    ident = tuple(range(1, nv + 1))
    def mul(img, t):            # apply t first, then img (both as tuples of signed images)
        return tuple(sc.map_lit(img, l) for l in t)
    elems, frontier = {ident}, [ident]
    for t in frontier:
        for g in gens:
            u = mul(g, t)
            if u not in elems:
                elems.add(u)
                frontier.append(u)
    return [{v: t[v - 1] for v in range(1, nv + 1)} for t in elems]


def test_bruteforce_planted_symmetry():
    from pysat.formula import CNF
    from pysat.solvers import Solver
    os.makedirs(fx("random"), exist_ok=True)
    rng = random.Random(20261130)
    swap = {1: 4, 2: 5, 3: 6, 4: 1, 5: 2, 6: 3}            # block swap
    flip = {1: -4, 2: -5, 3: -6, 4: -1, 5: -2, 6: -3}      # block swap with phase flips (--allow-negation)
    nv, n_sat, n_unsat, n_neg = 6, 0, 0, 0
    for trial in range(40):
        sigma = flip if trial % 4 == 3 else swap
        base = []
        for _ in range(rng.randint(3, 12)):
            vs = rng.sample(range(1, nv + 1), rng.choice((1, 2, 2, 3, 3)))
            base.append([v if rng.random() < 0.5 else -v for v in vs])
        cls = []
        for c in base:                                   # close under the planted involution
            cls.append(c)
            cls.append([sc.map_lit(sigma, l) for l in c])
        path = write_cnf(fx(f"random/r{trial}.cnf"), nv, [("", c) for c in cls])
        opts = (["--allow-negation"] if trial % 4 == 3 else []) + (["--primary", "1-6"] if trial % 2 else [])
        rep, out = run_tool(path, *opts, tag=f"random/r{trial}")
        regenerate_and_compare(rep, path, out)
        gens = [{int(k): w for k, w in g["img"].items()} for g in rep["generators"]]
        n_neg += any(w < 0 for g in gens for w in g.values())
        group = group_closure(gens, nv)
        occ = {abs(l) for c in cls for l in c}           # unused variables are not primary by default
        assert any(all(h[v] == sigma[v] for v in occ) for h in group), "planted symmetry not found"
        for h in group:                                  # every group element is a symmetry
            ok, _ = sc.ClauseSet(cls, [""] * len(cls)).check(sc.moved_part(h))
            assert ok
        vs = rep["order"]["vars"]
        chains = []
        for ch in rep["chains"]:
            img = gens[ch["generator"]]
            c, _ = sc.lex_chain(vs, {v: img.get(v, v) for v in vs}, ch["ebase"])
            chains.append((img, c, list(range(ch["ebase"], ch["ebase"] + ch["aux_vars"]))))
        assigns = [dict(zip(range(1, nv + 1), bits)) for bits in itertools.product((False, True), repeat=nv)]
        sb_ok = {}
        for x in assigns:
            key = tuple(x[v] for v in range(1, nv + 1))
            sb_ok[key] = all(chain_satisfiable(x, c, aux) for _, c, aux in chains)
            for img, c, aux in chains:                   # chain clauses mean exactly x <=lex x o pi
                assert chain_satisfiable(x, c, aux) == lex_leq(x, apply_assignment(x, img), vs)
        models = [x for x in assigns if satisfies(x, cls)]
        models_sb = [x for x in models if sb_ok[tuple(x[v] for v in range(1, nv + 1))]]
        assert bool(models_sb) == bool(models)
        for x in models:                                 # every model has an image that survives the chains
            assert any(satisfies(y, cls) and sb_ok[tuple(y[v] for v in range(1, nv + 1))]
                       for y in (apply_assignment(x, h) for h in group))
        with Solver(name="cd15", bootstrap_with=CNF(from_file=out).clauses) as s:
            assert s.solve() == bool(models)
        n_sat += bool(models)
        n_unsat += not models
    assert n_sat >= 5 and n_unsat >= 3 and n_neg >= 5, (n_sat, n_unsat, n_neg)


# ----------------------------------------------------------------------------- 5. negative controls

def test_verifier_rejects_non_symmetries():
    nv, cls = petersen_cnf(4)
    sel_cls = [c for t, c in cls if t == "nonedge"]
    sel = sc.ClauseSet(sel_cls, ["nonedge"] * len(sel_cls))
    prim, counted = set(range(1, 11)), set(range(1, 11))
    rot = {i + 1: (i + 1) % 5 + 1 for i in range(5)}
    rot.update({i + 6: (i + 1) % 5 + 6 for i in range(5)})
    assert sc.verify_generator(rot, sel, prim, counted, False, nv) == (True, [])
    ok, why = sc.verify_generator({1: 2, 2: 1}, sel, prim, counted, False, nv)   # not an automorphism
    assert not ok and "check 1 failed" in why[0]
    ok, why = sc.verify_generator({1: 2}, sel, prim, counted, False, nv)         # not a permutation
    assert not ok and "not a permutation" in why[0]
    ok, why = sc.verify_generator({1: 2, 2: 2}, sel, prim, counted, False, nv)
    assert not ok
    ok, why = sc.verify_generator({1: 11, 11: 1}, sel, prim, None, False, nv)    # leaves the primary set
    assert not ok and any("non-primary" in r for r in why)
    flip = {v: -v for v in range(1, 11)}
    ok, why = sc.verify_generator(flip, sel, prim, None, False, nv)              # phase flip, not allowed
    assert not ok and any("negated" in r for r in why)
    # through the CLI: a bad --extra-gen is rejected and never reported; a good one is accepted
    path, rep, out = petersen_run(4, extra=["--extra-gen", "1:2,2:1",
                                            "--extra-gen", ",".join(f"{v}:{w}" for v, w in rot.items())])
    assert [r["source"] for r in rep["rejected"]] == ["extra"]
    assert rep["rejected"][0]["img"] == {"1": 2, "2": 1}
    assert {"1": 2, "2": 1} not in [g["img"] for g in rep["generators"]]
    assert any(g["source"] == "extra" for g in rep["generators"])
    regenerate_and_compare(rep, path, out)
    assert cadical_sat(out) is True
    # check 3: a symmetry of the selected clauses that moves the counted set is rejected
    path = write_cnf(fx("counted.cnf"), 4, [("s", [1, 2, 3]), ("k", [1, 2, 4])])
    rep, _ = run_tool(path, "--families", "s", "--primary", "1-3", "--counted", "1-2",
                      "--extra-gen", "1:3,3:1")
    assert any("check 3 failed" in r for r in rep["rejected"][0]["reasons"])
    assert rep["group"]["order"] == "2"                  # nauty only finds (1 2): the counted set is a colour
    # duplicate clauses: (1)(1)(2) is symmetric as a set but not as a multiset
    path = write_cnf(fx("dups.cnf"), 2, [("", [1]), ("", [1]), ("", [2])])
    rep, _ = run_tool(path, "--extra-gen", "1:2,2:1")
    assert rep["group"]["order"] == "1" and rep["generators"] == [] and len(rep["rejected"]) == 1


# ----------------------------------------------------------------------------- 6. orbit-split certificate

def test_split_certificate_petersen():
    path, rep, out = petersen_run(5)
    with open(fx("petersen_k5.split.json")) as f:
        cert = json.load(f)
    assert cert["checks"]["all_passed"] and cert["orbit_kind"] == "variables"
    assert cert["rep"] == [1] and cert["orbits"] == [list(range(1, 11))]
    edges = {frozenset((-(u + 1), -(w + 1))) for u, w in PETERSEN}
    gens = [{int(k): w for k, w in g.items()} for g in cert["generators"]]
    for v in cert["primary"]:
        s = cert["sym"][v]
        assert s[cert["rep"][cert["orb"][v]]] == v
        assert sorted(s[u] for u in range(1, 11)) == list(range(1, 11))
        assert {frozenset(-s[-l] for l in e) for e in edges} == edges       # preserves the nonedge clauses
        assert all(cert["orb"][s[u]] == cert["orb"][u] for u in range(1, 11))
        t = list(range(11))                                                  # recompose from the word
        for gi in cert["words"][v]:
            t = [0] + [gens[gi].get(t[u], t[u]) for u in range(1, 11)]
        assert t == s
    assert rep["split_cert"]["checks"] is True


# ----------------------------------------------------------------------------- extras

def test_vf2_fallback_matches_nauty():
    nv, cls, _ = php(3, 2)
    path = write_cnf(fx("php32.cnf"), nv, cls)
    a, _ = run_tool(path, tag="php32_nauty")
    b, _ = run_tool(path, "--engine", "vf2", tag="php32_vf2")
    assert a["group"]["order"] == b["group"]["order"] == "12"
    assert a["group"]["verified_order"] == b["group"]["verified_order"] == "12"
    path = fx("php32.cnf")                               # dreadnaut missing: automatic fallback, with a warning
    c, out = run_tool(path, "--dreadnaut", fx("no-such-dreadnaut"), tag="php32_nodread")
    assert "VF2" in c["group"]["engine"] and c["group"]["order"] == "12"
    assert any("not an executable" in w for w in c["warnings"])
    regenerate_and_compare(c, path, out)
    nv, cls = petersen_cnf(4)
    path = write_cnf(fx("petersen_vf2.cnf"), nv, cls)
    b, _ = run_tool(path, "--families", "nonedge", "--engine", "vf2", tag="petersen_vf2")
    assert b["group"]["order"] == "120" and b["group"]["verified_order"] == "120"
    # a candidate that repeats a verified generator is not listed (or chained) twice
    a, _ = run_tool(path, "--families", "nonedge", tag="petersen_nodup")
    g0 = ",".join(f"{k}:{w}" for k, w in a["generators"][0]["img"].items())
    d, _ = run_tool(path, "--families", "nonedge", "--extra-gen", g0, tag="petersen_dup")
    assert [g["img"] for g in d["generators"]] == [g["img"] for g in a["generators"]]
    assert any("repeats verified generator 0" in w for w in d["warnings"])
    assert len(d["chains"]) == len(d["generators"])


def test_interchangeable_and_nonprimary():
    # x1..x4 each appear in the same single clause: S4, every transposition is a symmetry;
    # x5 x6 sit in a separate clause with a non-primary variable 7
    path = write_cnf(fx("inter.cnf"), 7, [("", [1, 2, 3, 4]), ("", [-5, 7]), ("", [-6, 7]), ("", [5, 6])])
    rep, _ = run_tool(path, "--primary", "1-6")
    assert rep["group"]["order"] == "48"                 # S4 x S2
    assert rep["interchangeable"]["cohorts"] == [[1, 2, 3, 4], [5, 6]]
    assert rep["interchangeable"]["capped"] is False
    # non-primary variables that must move with the primary ones: (1 2)(3 4) on clauses (1 3)(2 4)
    path = write_cnf(fx("nonprim.cnf"), 4, [("", [1, 3]), ("", [2, 4])])
    rep, _ = run_tool(path, "--primary", "1-2")
    assert rep["generators"] == [] and len(rep["rejected"]) == 1     # restriction (1 2) is not a symmetry
    assert "check 1 failed" in rep["rejected"][0]["reasons"][0]
    rep, _ = run_tool(path, "--primary", "1-2", "--fix-nonprimary", tag="nonprim_fixed")
    assert rep["group"]["order"] == "1" and rep["generators"] == []


def test_cli_and_errors():
    nv, cls, _ = php(3, 2)
    path = write_cnf(fx("php32.cnf"), nv, cls)
    py = sys.executable
    p = subprocess.run([py, TOOL, path, "--emit-json", fx("php32_cli.json")], capture_output=True, text=True)
    assert p.returncode == 0, p.stderr
    assert "|Aut| = 12" in p.stdout and "obligations" in p.stdout
    p = subprocess.run([py, TOOL, path, "--families", "nosuchtag"], capture_output=True, text=True)
    assert p.returncode == 2 and "nosuchtag" in p.stderr
    with open(path + ".fam", "w") as f:
        f.write("a\nb\n")                                # wrong number of tags
    p = subprocess.run([py, TOOL, path], capture_output=True, text=True)
    os.remove(path + ".fam")
    assert p.returncode == 2 and "tags for" in p.stderr


# ----------------------------------------------------------------------------- runner

TESTS = [test_lex_chain_exact, test_php54_unsat_php44_sat, test_petersen_counter,
         test_bruteforce_planted_symmetry, test_verifier_rejects_non_symmetries,
         test_split_certificate_petersen, test_vf2_fallback_matches_nauty,
         test_interchangeable_and_nonprimary, test_cli_and_errors]

if __name__ == "__main__":
    t_all, failed = time.time(), 0
    for t in TESTS:
        t0 = time.time()
        try:
            t()
            print(f"PASS {t.__name__} ({time.time() - t0:.2f} s)")
        except Exception:
            failed += 1
            import traceback
            traceback.print_exc()
            print(f"FAIL {t.__name__} ({time.time() - t0:.2f} s)")
    print(f"{len(TESTS) - failed} passed, {failed} failed in {time.time() - t_all:.2f} s")
    sys.exit(1 if failed else 0)
