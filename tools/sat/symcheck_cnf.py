#!/usr/bin/env python3
"""symcheck_cnf.py -- symmetries of a tagged DIMACS CNF, verified, with lex-leader chains and
the proof obligations a Lean proof must discharge.

Usage
-----
  python3 symcheck_cnf.py CNF [--families T1,T2] [--primary A-B[,C-D]] [--counted A-B]
      [--allow-negation] [--order v1,v2,...] [--max-chain L] [--gens i,j,...]
      [--emit-cnf OUT.cnf] [--emit-json OUT.json] [--split-cert OUT.json]
      [--fam PATH] [--names PATH] [--engine auto|nauty|vf2] [--fix-nonprimary]
      [--extra-gen v:w,v:w ...] [--pair-cap N] [--quiet]

Method
------
1. Read the CNF (`p cnf NV NC`, one clause per line ending in 0, `c` comment lines allowed),
   the clause tags (sidecar `<cnf>.fam` with exactly one tag per clause in clause order, or
   comment lines `c tag <name>` that tag every following clause until the next such line;
   untagged clauses get the tag '') and optional variable names (`<cnf>.names`, line i =
   variable i; only carried into the report).
2. The *selected* clauses are those whose tag is in --families (default: all clauses).
   The *primary* variables (--primary, default: every variable of the selected clauses) are
   the ones over which symmetries are reported and lex chains are built.
3. The standard coloured graph of the selected clauses: two literal vertices per variable
   (v and -v, joined by an edge), one vertex per distinct clause (joined to its literals).
   nauty cells (colours): clause vertices by their tag multiset (a duplicated clause carries
   its multiplicity, so automorphisms preserve the clause multiset and the tags); positive and
   negative literal vertices in different cells unless --allow-negation; the --counted
   variables (positive and negative literals always apart, so their images stay positive),
   the other primary variables and the non-primary variables in separate cells. Non-primary
   variables may move among themselves (--fix-nonprimary gives each its own cell, so nauty
   returns the pointwise stabiliser instead).
4. nauty's `dreadnaut` (sparse mode) computes generators and the group size of that graph;
   every returned permutation is re-checked to be a colour-preserving graph automorphism.
   Fallback when dreadnaut is missing (or --engine vf2): networkx VF2 enumerates all
   automorphisms of tiny inputs (capped, with a warning) and a generating set is picked greedily.
5. Each generator becomes a variable map img[v] = w or -w (DIMACS signed literal: the image of
   the positive literal v) and is restricted to the primary variables. VERIFICATION (never
   skipped): the map is a signed permutation of its moved variables; (1) it maps the selected
   clauses, as a multiset of literal sets, onto itself; (2) it moves only primary variables,
   so it maps primary variables to primary variables (and fixes every other variable);
   (3) with --counted it maps the counted set onto itself with positive images; without
   --allow-negation every image is positive. Failing generators (nauty's restricted ones, or
   candidates given with --extra-gen) are discarded and listed under `rejected`; only
   verified generators are reported, counted in orbits, or used for chains.
6. Reported: the orbits of the primary variables (`cohorts`), the cohorts of interchangeable
   variables (every transposition (u v) inside a cohort maps the selected clause multiset onto
   itself; tested directly), the order of the verified group (Schreier-Sims, best effort), the
   chains, the obligations, and optionally an orbit-split certificate (--split-cert).

Lex-leader chains -- EXACT format (shared with the Lean library SatEncodings)
------------------------------------------------------------------------------
For a generator with image map img and the variable order vs (most significant first; default
the primary variables in increasing order, or --order; truncated to its first L variables by
--max-chain L, which is sound because a prefix of a lex-smaller-or-equal word is still
lex-smaller-or-equal) the chain encodes  x|vs <=_lex (x o pi)|vs,  where (x o pi)(v) is the value
of the literal img[v] and false < true. Auxiliary variables e_q (q = 1..len(vs)-1) are
ebase + q - 1; e_0 is the constant TRUE (its negated literal is simply omitted). For q = 0 ..
len(vs)-1, with x = vs[q] and y = img[vs[q]], the clauses are, in this order,
    C1: [-e_q, -x,  y]                     (always)
    C2: [-e_q, -x, -y, e_{q+1}]            (only if q+1 < len(vs))
    C3: [-e_q,  x,  y, e_{q+1}]            (only if q+1 < len(vs))
then each clause has duplicate literals removed, is DROPPED if it contains a literal and its
negation, and is written sorted by (abs(lit), lit). See lex_chain() (the reference
implementation, verbatim). The first chain starts at ebase = NV + 1; the next chain starts at
ebase + (len(vs) - 1); chains follow the order of the chained generators. --emit-cnf writes all
input clauses unchanged and in order, then the chain clauses, with an updated `p cnf` header.

Obligations (listed in the JSON report under `obligations`)
------------------------------------------------------------
O1  Each generator maps the selected clause set onto itself (kernel-checkable by SatEncodings'
    `symOK`); the tool has checked it, Lean must re-check it.
O2  For every clause family NOT selected that mentions primary variables (e.g. a cardinality
    counter): the meaning of that family is invariant under each generator. The tool does not
    prove this; it is the user's obligation (it reports whether the family happens to be
    syntactically invariant, and whether its other variables are private to it).
O3  Coverage: by SatEncodings' lex-leader theorem (an assignment of minimal lexicographic code
    among all models is <=_lex its image under every generator), the chains exclude no model
    class. This needs O1 and O2 (and O4) so that the image of a model is again a model.
O4  (with --counted) the counted set is mapped onto itself with positive images (checked).
O5  The appended clauses are exactly the lex_chain() clauses of the listed generators with the
    listed ebases, on fresh variables NV+1.. (Lean regenerates them from the JSON).
O6  (with --split-cert) each sym[v] is a symmetry and maps rep[orb[v]] to v.

Rule C2: coverage is never accepted from matching counts. Equal numbers of models, orbit
representatives or solver answers are never evidence that the chains lose no model class;
the only coverage argument this tool states is the lex-leader theorem with O1-O4.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections import Counter, defaultdict

TOOL = "symcheck_cnf"
VERSION = "1.0 (2026-11-30)"
UNTAGGED = "@untagged"          # how to name the empty tag '' on the command line
DEFAULT_DREADNAUT = "/opt/homebrew/bin/dreadnaut"
VF2_MAX_VERTICES = 400          # the VF2 fallback is for tiny inputs only
VF2_MAX_AUTS = 20000


class SymcheckError(Exception):
    """A user-facing error (bad input or options)."""


# ----------------------------------------------------------------------------- literals, clauses

def lit_order(lit):
    return (abs(lit), lit)


def clause_key(lits):
    """A clause as a literal set: duplicate literals removed, sorted by (abs(lit), lit)."""
    return tuple(sorted(set(lits), key=lit_order))


def map_lit(img, lit):
    """Image of a signed literal under img (img[v] is the signed image of the positive literal v)."""
    w = img.get(lit if lit > 0 else -lit)
    if w is None:
        return lit
    return w if lit > 0 else -w


def image_key(img, key):
    return tuple(sorted({map_lit(img, l) for l in key}, key=lit_order))


def moved_part(img):
    return {v: w for v, w in img.items() if w != v}


def signed_perm_problem(img, nv):
    """None if img (variable -> signed literal) is a signed permutation of its moved variables."""
    for v, w in img.items():
        if not isinstance(v, int) or not 1 <= v <= nv:
            return f"variable {v} is outside 1..{nv}"
        if not isinstance(w, int) or w == 0 or abs(w) > nv:
            return f"image {w} of variable {v} is outside +-1..{nv}"
    moved = {v for v, w in img.items() if w != v}
    targets = [abs(img[v]) for v in moved]
    if len(set(targets)) != len(targets):
        return "not injective: two variables have the same image variable"
    if set(targets) != moved:
        return "not a permutation: the image variables differ from the moved variables"
    return None


class ClauseSet:
    """A multiset of clauses: distinct literal sets with multiplicities and tag multisets."""

    def __init__(self, clauses, tags):
        self.mult = Counter()
        self.tagmult = defaultdict(Counter)
        for lits, tag in zip(clauses, tags):
            k = clause_key(lits)
            self.mult[k] += 1
            self.tagmult[k][tag] += 1
        self.by_var = defaultdict(list)
        for k in self.mult:
            for v in {abs(l) for l in k}:
                self.by_var[v].append(k)
        self.size = sum(self.mult.values())

    @property
    def variables(self):
        return set(self.by_var)

    def check(self, img, tags=False):
        """(ok, witness). img must be a signed permutation (signed_perm_problem(img) is None).

        ok is True iff img maps this clause multiset onto itself (with tags=True: also every
        clause onto a clause with the same tag multiset). Only clauses that touch a moved
        variable can change, and img permutes those injectively, so comparing multiplicities
        clause by clause decides multiset equality."""
        seen = set()
        for v, w in img.items():
            if w == v:
                continue
            for k in self.by_var.get(v, ()):
                if k in seen:
                    continue
                seen.add(k)
                k2 = image_key(img, k)
                if self.mult.get(k2, 0) != self.mult[k]:
                    return False, (k, k2)
                if tags and self.tagmult.get(k2) != self.tagmult[k]:
                    return False, (k, k2)
        return True, None


# ----------------------------------------------------------------------------- input

class CNF:
    pass


def read_cnf(path, fam_path=None, names_path=None, sidecars=True):
    """Parse a DIMACS CNF with optional tags and names (see the module docstring)."""
    try:
        raw = open(path, "rb").read()
    except OSError as e:
        raise SymcheckError(f"cannot read {path}: {e}")
    cnf = CNF()
    cnf.path = path
    cnf.sha256 = hashlib.sha256(raw).hexdigest()
    nv = nc = None
    clauses, ctags = [], []
    cur_tag, saw_ctag = "", False
    pending, pending_tag = [], None
    for lineno, line in enumerate(raw.decode("ascii", "replace").splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        if s[0] == "c":
            parts = s.split(None, 2)
            if len(parts) >= 2 and parts[0] == "c" and parts[1] == "tag":
                cur_tag = parts[2].strip() if len(parts) > 2 else ""
                saw_ctag = True
            continue
        if s[0] == "p":
            parts = s.split()
            if len(parts) != 4 or parts[1] != "cnf" or nv is not None:
                raise SymcheckError(f"{path}:{lineno}: bad or repeated header {s!r}")
            nv, nc = int(parts[2]), int(parts[3])
            continue
        if s[0] == "%":
            break
        if nv is None:
            raise SymcheckError(f"{path}:{lineno}: clause before the 'p cnf' header")
        for tok in s.split():
            try:
                lit = int(tok)
            except ValueError:
                raise SymcheckError(f"{path}:{lineno}: bad token {tok!r}")
            if lit == 0:
                clauses.append(pending)
                ctags.append(cur_tag if pending_tag is None else pending_tag)
                pending, pending_tag = [], None
            else:
                if abs(lit) > nv:
                    raise SymcheckError(f"{path}:{lineno}: literal {lit} exceeds NV={nv}")
                if not pending:
                    pending_tag = cur_tag
                pending.append(lit)
    if nv is None:
        raise SymcheckError(f"{path}: no 'p cnf' header")
    if pending:
        raise SymcheckError(f"{path}: the last clause is not terminated by 0")
    if len(clauses) != nc:
        raise SymcheckError(f"{path}: header says {nc} clauses, found {len(clauses)}")
    cnf.nv, cnf.nc, cnf.clauses = nv, nc, clauses
    cnf.tag_warning = None
    if fam_path is None and sidecars and os.path.exists(path + ".fam"):
        fam_path = path + ".fam"
    if fam_path is not None:
        lines = open(fam_path).read().split("\n")
        if lines and lines[-1] == "":
            lines.pop()
        if len(lines) != nc:
            raise SymcheckError(f"{fam_path}: {len(lines)} tags for {nc} clauses (need exactly one per clause)")
        cnf.tags = [t.strip() for t in lines]
        cnf.tag_source = fam_path
        if saw_ctag and cnf.tags != ctags:
            cnf.tag_warning = f"{fam_path} disagrees with the 'c tag' comment lines; using {fam_path}"
    elif saw_ctag:
        cnf.tags, cnf.tag_source = ctags, "c tag comment lines"
    else:
        cnf.tags, cnf.tag_source = [""] * nc, None
    cnf.names, cnf.names_path = None, None
    if names_path is None and sidecars and os.path.exists(path + ".names"):
        names_path = path + ".names"
    if names_path is not None:
        lines = open(names_path).read().split("\n")
        if lines and lines[-1] == "":
            lines.pop()
        cnf.names = {i + 1: n.strip() for i, n in enumerate(lines[:nv])}
        cnf.names_path = names_path
    return cnf


def parse_varlist(specs, nv, what):
    """'1-78,80' (repeatable) -> [1, ..., 78, 80] in the order given ('5-3' -> [5, 4, 3])."""
    out = []
    for spec in specs or []:
        for part in str(spec).split(","):
            part = part.strip()
            if not part:
                continue
            m = re.fullmatch(r"(\d+)\s*-\s*(\d+)", part)
            if m:
                a, b = int(m.group(1)), int(m.group(2))
                out.extend(range(a, b + 1) if a <= b else range(a, b - 1, -1))   # 12-1 counts down
            elif part.isdigit():
                out.append(int(part))
            else:
                raise SymcheckError(f"{what}: bad item {part!r} (use A-B or single numbers)")
    for v in out:
        if not 1 <= v <= nv:
            raise SymcheckError(f"{what}: variable {v} is outside 1..{nv}")
    return out


def ranges_str(vs):
    vs = sorted(set(vs))
    out, i = [], 0
    while i < len(vs):
        j = i
        while j + 1 < len(vs) and vs[j + 1] == vs[j] + 1:
            j += 1
        out.append(str(vs[i]) if i == j else f"{vs[i]}-{vs[j]}")
        i = j + 1
    return ",".join(out)


def parse_extra_gen(spec, nv):
    """'1:2,2:1,3:-3' -> {1: 2, 2: 1, 3: -3}."""
    img = {}
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        m = re.fullmatch(r"(\d+)\s*:\s*(-?\d+)", part)
        if not m:
            raise SymcheckError(f"--extra-gen: bad item {part!r} (use v:w with signed w)")
        v, w = int(m.group(1)), int(m.group(2))
        if v in img:
            raise SymcheckError(f"--extra-gen: variable {v} given twice")
        img[v] = w
    return img


# ----------------------------------------------------------------------------- graph and automorphisms

class Graph:
    pass


def build_graph(sel, gvars, primary, counted, allow_negation, fix_nonprimary):
    """The coloured literal/clause graph of the selected clause multiset (see step 3)."""
    g = Graph()
    g.vars = sorted(gvars)
    vidx = {v: i for i, v in enumerate(g.vars)}
    g.pos = {v: 2 * vidx[v] for v in g.vars}
    g.neg = {v: 2 * vidx[v] + 1 for v in g.vars}
    nlit = 2 * len(g.vars)
    keys = sorted(sel.mult, key=lambda k: (len(k), [lit_order(l) for l in k]))
    g.n = nlit + len(keys)
    g.lit_of_vertex = [0] * nlit
    for v in g.vars:
        g.lit_of_vertex[g.pos[v]] = v
        g.lit_of_vertex[g.neg[v]] = -v
    adj = [set() for _ in range(g.n)]
    for v in g.vars:
        adj[g.pos[v]].add(g.neg[v])
        adj[g.neg[v]].add(g.pos[v])
    for j, k in enumerate(keys):
        c = nlit + j
        for l in k:
            u = g.pos[l] if l > 0 else g.neg[-l]
            adj[c].add(u)
            adj[u].add(c)
    g.adj = [sorted(a) for a in adj]
    cells = []

    def lit_cells(vs, split):
        if not vs:
            return
        if split:
            cells.append([g.pos[v] for v in vs])
            cells.append([g.neg[v] for v in vs])
        else:
            cells.append([g.pos[v] for v in vs] + [g.neg[v] for v in vs])

    counted = counted or set()
    lit_cells([v for v in g.vars if v in counted], True)
    lit_cells([v for v in g.vars if v in primary and v not in counted], not allow_negation)
    nonprim = [v for v in g.vars if v not in primary]
    if fix_nonprimary:
        for v in nonprim:
            cells.append([g.pos[v]])
            cells.append([g.neg[v]])
    else:
        lit_cells(nonprim, not allow_negation)
    by_colour = defaultdict(list)
    for j, k in enumerate(keys):
        by_colour[tuple(sorted(sel.tagmult[k].items()))].append(nlit + j)
    for colour in sorted(by_colour):
        cells.append(by_colour[colour])
    g.cells = cells
    g.nedges = sum(len(a) for a in g.adj) // 2
    return g


def check_graph_automorphism(g, perm):
    """Re-check a permutation returned by the engine: bijective, colour- and edge-preserving."""
    if sorted(perm) != list(range(g.n)):
        return False
    for cell in g.cells:
        s = set(cell)
        if any(perm[u] not in s for u in cell):
            return False
    if getattr(g, "adjset", None) is None:
        g.adjset = [set(a) for a in g.adj]
    adjset = g.adjset
    for u in range(g.n):
        pu = perm[u]
        for w in g.adj[u]:
            if perm[w] not in adjset[pu]:
                return False
    return True


def dreadnaut_script(g):
    out = ["As", "l=0 -m +a +p", f"n={g.n} g"]
    for u in range(g.n):
        nb = [w for w in g.adj[u] if w > u]
        if nb:
            out.append(f"{u}: " + " ".join(map(str, nb)))
    out.append(".")
    out.append("f=[" + "|".join(",".join(map(str, c)) for c in g.cells) + "]")
    out.append("x")
    out.append("q")
    return "\n".join(out) + "\n"


def run_dreadnaut(g, dreadnaut, timeout):
    t0 = time.time()
    try:
        proc = subprocess.run(["nice", "-n", "10", dreadnaut], input=dreadnaut_script(g),
                              capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise SymcheckError(f"dreadnaut did not finish within {timeout} s (raise --timeout)")
    out = proc.stdout
    m = re.search(r"(\d+) orbits?; grpsize=([^;]+); (\d+) gens?;", out)
    if not m:
        raise SymcheckError("could not parse dreadnaut output:\n" + out[-2000:] + proc.stderr[-2000:])
    nums = []
    for line in out[:m.start()].splitlines():
        s = line.strip()
        if not s or s.startswith("[") or re.search(r"[A-Za-z=]", s):
            continue
        nums.extend(int(t) for t in s.split())
    ngens = int(m.group(3))
    if len(nums) != ngens * g.n:
        raise SymcheckError(f"dreadnaut printed {len(nums)} numbers for {ngens} generators of degree {g.n}")
    perms = [nums[i * g.n:(i + 1) * g.n] for i in range(ngens)]
    cpu = re.search(r"cpu time = ([0-9.]+)", out)
    info = {"engine": f"dreadnaut ({dreadnaut}, sparse mode As)", "order": m.group(2).strip(),
            "graph_orbits": int(m.group(1)), "generators": ngens,
            "cpu_seconds": float(cpu.group(1)) if cpu else None,
            "wall_seconds": round(time.time() - t0, 3), "exact": True}
    return perms, info


def compose(p, q):
    """p after q on range(n): x -> p[q[x]]."""
    return tuple([p[x] for x in q])


def run_vf2(g, cap=VF2_MAX_AUTS):
    """Fallback: enumerate all colour-preserving automorphisms with networkx VF2 (tiny inputs)."""
    if g.n > VF2_MAX_VERTICES:
        raise SymcheckError(f"VF2 fallback refused: {g.n} vertices > {VF2_MAX_VERTICES} (install nauty)")
    import networkx as nx
    from networkx.algorithms.isomorphism import GraphMatcher
    t0 = time.time()
    colour = {}
    for ci, cell in enumerate(g.cells):
        for u in cell:
            colour[u] = ci
    G = nx.Graph()
    for u in range(g.n):
        G.add_node(u, c=colour[u])
    for u in range(g.n):
        for w in g.adj[u]:
            if w > u:
                G.add_edge(u, w)
    gm = GraphMatcher(G, G, node_match=lambda a, b: a["c"] == b["c"])
    auts, capped = [], False
    for iso in gm.isomorphisms_iter():
        auts.append(tuple(iso[u] for u in range(g.n)))
        if len(auts) >= cap:
            capped = True
            break
    ident = tuple(range(g.n))
    gens, closure = [], {ident}
    for a in auts:
        if a in closure:
            continue
        gens.append(a)
        closure, frontier = {ident}, [ident]
        for e in frontier:
            for s in gens:
                f = compose(s, e)
                if f not in closure:
                    closure.add(f)
                    frontier.append(f)
    info = {"engine": "networkx VF2 (fallback; enumerates every automorphism)",
            "order": str(len(auts)) + ("+ (capped)" if capped else ""),
            "graph_orbits": None, "generators": len(gens), "cpu_seconds": None,
            "wall_seconds": round(time.time() - t0, 3), "exact": not capped}
    if capped:
        print(f"warning: VF2 stopped after {cap} automorphisms; the generators may not generate the full group",
              file=sys.stderr)
    return [list(p) for p in gens], info


def perm_to_img(g, perm):
    """Vertex permutation -> {v: signed image literal} for every graph variable it moves."""
    img = {}
    for v in g.vars:
        w = g.lit_of_vertex[perm[g.pos[v]]]
        if w != v:
            img[v] = w
    return img


# ----------------------------------------------------------------------------- verification

def verify_generator(img, sel, primary, counted, allow_negation, nv):
    """The tool's own check of a candidate generator (never skipped). Returns (ok, reasons)."""
    img = moved_part(img)
    if not img:
        return False, ["identity on the variables (moves nothing)"]
    prob = signed_perm_problem(img, nv)
    if prob:
        return False, [prob]
    reasons = []
    if not allow_negation:
        neg = [v for v, w in img.items() if w < 0]
        if neg:
            reasons.append(f"maps variables {neg[:5]} to negated literals (phase flips) without --allow-negation")
    nonprim = sorted(v for v in img if v not in primary)
    if nonprim:
        reasons.append(f"moves non-primary variables {nonprim[:5]}{'...' if len(nonprim) > 5 else ''}"
                       " (check 2: primary variables must map to primary variables, all others stay fixed)")
    ok, wit = sel.check(img)
    if not ok:
        k, k2 = wit
        reasons.append(f"check 1 failed: clause {list(k)} maps to {list(k2)}, which is not in the selected "
                       "clause multiset with the same multiplicity")
    if counted is not None:
        bad = sorted(v for v in counted if v in img and (img[v] < 0 or img[v] not in counted))
        if bad:
            reasons.append(f"check 3 failed: counted variables {bad[:5]} map outside the counted set "
                           "or to negated literals")
    return (not reasons), reasons


# ----------------------------------------------------------------------------- group computations

def orbits_of(gens, points):
    """Orbits of the variables in points under the generators (signs ignored), sorted."""
    parent = {p: p for p in points}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for img in gens:
        for v, w in img.items():
            a, b = find(v), find(abs(w))
            if a != b:
                parent[max(a, b)] = min(a, b)
    groups = defaultdict(list)
    for p in points:
        groups[find(p)].append(p)
    return sorted((sorted(o) for o in groups.values()), key=lambda o: o[0])


def perm_group_order(gens, n, deadline, max_entries=30_000_000):
    """Order of the group generated by gens (tuples on range(n)): deterministic Schreier-Sims.

    Returns an int, or None when the deadline (time.time() value) passes, the transversals would
    store more than max_entries points in all, or the recursion gets too deep."""
    ident = tuple(range(n))
    gens = [tuple(p) for p in gens if tuple(p) != ident]
    if not gens:
        return 1
    stored = [0]

    def inv(p):
        r = [0] * n
        for i, x in enumerate(p):
            r[x] = i
        return tuple(r)

    base, S, T, tested = [], [], [], []

    def strip(h, i):
        while i < len(base):
            u = T[i].get(h[base[i]])
            if u is None:
                return h
            h = compose(inv(u), h)
            i += 1
        return h

    def add(i, h):                      # h fixes base[:i] and is not in <S[i]>
        if time.time() > deadline:
            raise TimeoutError
        if i == len(base):
            base.append(next(x for x in range(n) if h[x] != x))
            S.append([])
            T.append({base[-1]: ident})
            tested.append(set())
        S[i].append(h)
        Ti = T[i]
        frontier = list(Ti)
        for x in frontier:
            for s in S[i]:
                y = s[x]
                if y not in Ti:
                    Ti[y] = compose(s, Ti[x])
                    frontier.append(y)
                    stored[0] += n
                    if stored[0] > max_entries:
                        raise TimeoutError
        for x in list(Ti):
            for si in range(len(S[i])):
                if (x, si) in tested[i]:
                    continue
                tested[i].add((x, si))
                s = S[i][si]
                sg = compose(inv(Ti[s[x]]), compose(s, Ti[x]))
                r = strip(sg, i + 1)
                if r != ident:
                    add(i + 1, r)

    try:
        for h in gens:
            r = strip(h, 0)
            if r != ident:
                add(0, r)
    except (TimeoutError, RecursionError):
        return None
    order = 1
    for Ti in T:
        order *= len(Ti)
    return order


def verified_group_order(gens, primary, allow_negation, seconds=20.0):
    """Order of the group generated by the verified generators, acting on primary literals."""
    if not gens:
        return 1
    pts = sorted(primary)
    if allow_negation:
        idx = {}
        for i, v in enumerate(pts):
            idx[v], idx[-v] = 2 * i, 2 * i + 1
        lits = [l for v in pts for l in (v, -v)]
        perms = [tuple(idx[map_lit(img, l)] for l in lits) for img in gens]
        n = len(lits)
    else:
        idx = {v: i for i, v in enumerate(pts)}
        perms = [tuple(idx[img.get(v, v)] for v in pts) for img in gens]
        n = len(pts)
    return perm_group_order(perms, n, time.time() + seconds)


def interchangeable(sel, orbits, cap):
    """Cohorts of primary variables whose transpositions (u v) map the selected clause multiset
    onto itself. Inside each orbit every variable is tested against the first member of each
    cohort found so far; then every remaining pair inside each cohort is tested directly (up to
    the cap). The relation is an equivalence: (u w) = (v w)(u v)(v w)."""
    tests, capped, cohorts = 0, False, []
    for orb in orbits:
        if len(orb) < 2 or capped:
            continue
        found = []
        for v in orb:
            placed = False
            for coh in found:
                if tests >= cap:
                    capped = True
                    break
                tests += 1
                if sel.check({v: coh[0], coh[0]: v})[0]:
                    coh.append(v)
                    placed = True
                    break
            if capped:
                break
            if not placed:
                found.append([v])
        cohorts.extend(c for c in found if len(c) >= 2)
    direct, direct_failed, direct_capped = 0, [], False
    for coh in cohorts:
        for a in range(1, len(coh)):
            for b in range(a + 1, len(coh)):
                if direct >= cap:
                    direct_capped = True
                    break
                direct += 1
                u, w = coh[a], coh[b]
                if not sel.check({u: w, w: u})[0]:
                    direct_failed.append([u, w])
    if direct_failed:   # impossible for a correct implementation (conjugation argument)
        raise SymcheckError(f"internal error: transpositions {direct_failed[:3]} failed inside a cohort")
    note = ("Every transposition (u v) of two variables in the same listed cohort maps the selected clause "
            "multiset onto itself; each was tested directly (members against the cohort's first member, then "
            "all remaining pairs). Pairs were only tested inside orbits of the verified group.")
    if capped or direct_capped:
        note += f" CAPPED at {cap} tests: cohorts may be incomplete and some pairs were not tested directly."
    return {"cohorts": [sorted(c) for c in cohorts], "tests": tests, "pairs_tested_directly": direct,
            "cap": cap, "capped": capped or direct_capped, "note": note}


def split_certificate(gens, primary, orbits, sel, nv):
    """Orbit-split certificate by BFS over the generators (a Schreier vector on literals).

    sym[v] maps variable u to sym[v][u]; sym[v] = g_{w[k-1]} o ... o g_{w[0]} for w = words[v]
    (apply g_{w[0]} first). Orbits are numbered in order of their smallest variable; rep is that
    smallest variable; sym[v][rep[orb[v]]] == v."""
    prim = sorted(primary)
    maxp = prim[-1] if prim else 0
    ident = {u: u for u in prim}
    orb_of, reps, cert_orbits = {}, [], []
    sym, words = {}, {}
    for r in prim:
        if r in orb_of:
            continue
        oi = len(reps)
        reps.append(r)
        seen = {r: (ident, [])}
        frontier = [r]
        for lit in frontier:
            s, w = seen[lit]
            for gi, g in enumerate(gens):
                l2 = map_lit(g, lit)
                if l2 not in seen:
                    seen[l2] = ({u: map_lit(g, s[u]) for u in prim}, w + [gi])
                    frontier.append(l2)
        members = sorted(l for l in seen if l > 0 and l not in orb_of)
        cert_orbits.append(members)
        for v in members:
            orb_of[v] = oi
            sym[v], words[v] = seen[v]
    # the tool's checks of every sym[v]
    var_orbit = {}
    for i, o in enumerate(orbits):
        for v in o:
            var_orbit[v] = i
    failures = []
    for v in prim:
        s = sym[v]
        img = {u: s[u] for u in prim}
        prob = signed_perm_problem(moved_part(img), nv)
        if prob or set(abs(s[u]) for u in prim) != set(prim):
            failures.append(f"sym[{v}]: not a signed permutation of the primary variables")
            continue
        if any(var_orbit[abs(s[u])] != var_orbit[u] for u in prim):
            failures.append(f"sym[{v}]: does not map every orbit onto itself")
        if not sel.check(moved_part(img))[0]:
            failures.append(f"sym[{v}]: does not preserve the selected clause multiset")
        if s[reps[orb_of[v]]] != v:
            failures.append(f"sym[{v}]: maps rep {reps[orb_of[v]]} to {s[reps[orb_of[v]]]}, not to {v}")
    orb_list = [None] * (maxp + 1)
    sym_list = [None] * (maxp + 1)
    words_list = [None] * (maxp + 1)
    for v in prim:
        orb_list[v] = orb_of[v]
        full = list(range(maxp + 1))
        for u in prim:
            full[u] = sym[v][u]
        sym_list[v] = full
        words_list[v] = words[v]
    return {"orb": orb_list, "rep": reps, "orbits": cert_orbits, "sym": sym_list, "words": words_list,
            "checks": {"all_passed": not failures, "checked": len(prim), "failures": failures[:50]}}


# ----------------------------------------------------------------------------- lex-leader chains

def lex_chain(vs, img, ebase):
    out = []
    n = len(vs)
    def E(q):  # None means the constant TRUE
        return None if q == 0 else ebase + q - 1
    for q in range(n):
        x, y = vs[q], img[vs[q]]
        e, e1 = E(q), (E(q + 1) if q + 1 < n else 'NONE')
        pre = [] if e is None else [-e]
        cls = [pre + [-x, y]]
        if q + 1 < n:
            cls.append(pre + [-x, -y, e1])
            cls.append(pre + [x, y, e1])
        for c in cls:
            s = set(c)
            if any(-l in s for l in s):
                continue
            out.append(sorted(s, key=lambda v: (abs(v), v)))
    return out, ebase + max(n - 1, 0)


def chain_img(img, vs):
    """The full image map over the order vs (identity where the generator fixes a variable)."""
    return {v: img.get(v, v) for v in vs}


def build_chains(gens, chosen, vs, nv):
    """Chains for the chosen generator indices, ebase starting at NV+1, in the order given."""
    ebase, chains, clauses = nv + 1, [], []
    for gi in chosen:
        cls, nxt = lex_chain(vs, chain_img(gens[gi], vs), ebase)
        chains.append({"generator": gi, "ebase": ebase, "aux_vars": nxt - ebase, "clauses": len(cls),
                       "first_clause": None})
        clauses.append(cls)
        ebase = nxt
    return chains, clauses, ebase - 1


def write_cnf(path, nv, clauses):
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, list(c) + [0])) + "\n")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


# ----------------------------------------------------------------------------- main

def build_parser():
    p = argparse.ArgumentParser(
        prog="symcheck_cnf.py",
        description="Find verified symmetries of a tagged DIMACS CNF (nauty), emit lex-leader chains in the "
                    "SatEncodings format, and list the proof obligations.")
    p.add_argument("cnf")
    p.add_argument("--families", help="comma list of clause tags forming the symmetric base set "
                   f"(default: all clauses; {UNTAGGED} names untagged clauses)")
    p.add_argument("--primary", action="append", help="primary variables, e.g. 1-78 (repeatable or comma list; "
                   "default: every variable of the selected clauses)")
    p.add_argument("--counted", action="append", help="primary variables that an excluded family counts")
    p.add_argument("--allow-negation", action="store_true", help="allow phase flips v -> -w")
    p.add_argument("--order", action="append", help="variable order for the chains (default: primary increasing)")
    p.add_argument("--max-chain", type=int, help="truncate every chain to the first L variables of the order")
    p.add_argument("--gens", help="comma list of generator indices to chain (default: all verified)")
    p.add_argument("--emit-cnf", help="write input clauses + chain clauses")
    p.add_argument("--emit-json", help="write the JSON report")
    p.add_argument("--split-cert", help="write an orbit-split certificate (JSON)")
    p.add_argument("--fam", help="clause tag file (default <cnf>.fam if it exists)")
    p.add_argument("--names", help="variable name file (default <cnf>.names if it exists)")
    p.add_argument("--engine", choices=["auto", "nauty", "vf2"], default="auto")
    p.add_argument("--dreadnaut", help=f"path to dreadnaut (default: {DEFAULT_DREADNAUT}, then PATH)")
    p.add_argument("--fix-nonprimary", action="store_true",
                   help="give every non-primary variable its own colour (nauty then fixes them)")
    p.add_argument("--extra-gen", action="append", default=[],
                   help="a candidate generator 'v:w,v:w,...' (signed w); verified like nauty's")
    p.add_argument("--pair-cap", type=int, default=20000, help="cap on transposition tests (default 20000)")
    p.add_argument("--order-seconds", type=float, default=20.0, help="time limit for the Schreier-Sims order")
    p.add_argument("--timeout", type=float, default=600.0, help="dreadnaut time limit in seconds")
    p.add_argument("--quiet", action="store_true", help="no summary on stdout")
    return p


def run(args):
    """Do everything; return the report dict (also written with --emit-json)."""
    t_start = time.time()
    cnf = read_cnf(args.cnf, args.fam, args.names)
    all_tags = sorted(set(cnf.tags))
    if args.families:
        families = []
        for t in args.families.split(","):
            t = t.strip()
            families.append("" if t == UNTAGGED else t)
        missing = [t for t in families if t not in all_tags]
        if missing:
            raise SymcheckError(f"--families: no clause has tag(s) {missing}; tags present: {all_tags}")
        famset = set(families)
    else:
        famset = None
    sel_idx = [i for i, t in enumerate(cnf.tags) if famset is None or t in famset]
    sel = ClauseSet([cnf.clauses[i] for i in sel_idx], [cnf.tags[i] for i in sel_idx])
    if args.primary:
        primary = set(parse_varlist(args.primary, cnf.nv, "--primary"))
    else:
        primary = sel.variables
    if not primary:
        raise SymcheckError("no primary variables (the selected clauses are empty and --primary was not given)")
    counted = None
    if args.counted:
        counted = set(parse_varlist(args.counted, cnf.nv, "--counted"))
        if not counted <= primary:
            raise SymcheckError(f"--counted must be a subset of the primary variables; outside: "
                                f"{ranges_str(counted - primary)}")
    if args.order:
        order = parse_varlist(args.order, cnf.nv, "--order")
        if len(set(order)) != len(order):
            raise SymcheckError("--order lists a variable twice")
        if not set(order) <= primary:
            raise SymcheckError(f"--order may only list primary variables; outside: {ranges_str(set(order) - primary)}")
    else:
        order = sorted(primary)
    if args.max_chain is not None and args.max_chain < 0:
        raise SymcheckError("--max-chain must be >= 0")
    vs = order[:args.max_chain] if args.max_chain is not None else list(order)

    # ---- automorphisms
    gvars = sel.variables | primary
    g = build_graph(sel, gvars, primary, counted, args.allow_negation, args.fix_nonprimary)
    warnings = []
    if cnf.tag_warning:
        warnings.append(cnf.tag_warning)
    dread = args.dreadnaut or (DEFAULT_DREADNAUT if os.path.isfile(DEFAULT_DREADNAUT) else
                               shutil.which("dreadnaut")) or DEFAULT_DREADNAUT
    if not (os.path.isfile(dread) and os.access(dread, os.X_OK)):
        if args.dreadnaut:
            warnings.append(f"--dreadnaut {args.dreadnaut} is not an executable file")
        dread = None
    engine = args.engine
    if engine == "auto":
        engine = "nauty" if dread else "vf2"
        if not dread:
            warnings.append("dreadnaut not found: using the networkx VF2 fallback (tiny inputs only)")
    if engine == "nauty":
        if not dread:
            raise SymcheckError("--engine nauty: dreadnaut not found")
        perms, ginfo = run_dreadnaut(g, dread, args.timeout)
    else:
        perms, ginfo = run_vf2(g)
    for p in perms:
        if not check_graph_automorphism(g, p):
            raise SymcheckError("the automorphism engine returned a permutation that is not a colour-preserving "
                                "automorphism of the graph (parser or engine fault)")

    # ---- candidates -> verification
    candidates = []
    for i, p in enumerate(perms):
        full = perm_to_img(g, p)
        restricted = {v: w for v, w in full.items() if v in primary}
        nonprim_moved = sum(1 for v in full if v not in primary)
        candidates.append(("engine", i, restricted, nonprim_moved))
    for j, spec in enumerate(args.extra_gen):
        candidates.append(("extra", j, parse_extra_gen(spec, cnf.nv), 0))
    gens, gen_records, rejected, trivial = [], [], [], 0
    for source, i, img, nonprim_moved in candidates:
        if source == "engine" and not moved_part(img):
            trivial += 1            # moved only non-primary variables: nothing to report
            continue
        ok, reasons = verify_generator(img, sel, primary, counted, args.allow_negation, cnf.nv)
        rec_img = {str(v): w for v, w in sorted(moved_part(img).items())}
        if not ok:
            rejected.append({"source": source, "source_index": i, "img": rec_img, "reasons": reasons,
                             "nonprimary_moved_by_engine": nonprim_moved})
            continue
        img = moved_part(img)
        if img in gens:
            warnings.append(f"{source} generator #{i} repeats verified generator {gens.index(img)}; not listed twice")
            continue
        gens.append(img)
        rec = {"index": len(gen_records), "img": rec_img, "verified": True, "moves": len(img),
               "tags_preserved": sel.check(img, tags=True)[0], "source": source, "source_index": i}
        if nonprim_moved:
            rec["restricted_from_engine"] = f"the engine's generator also moved {nonprim_moved} non-primary " \
                                            "variables; this is its restriction to the primary variables, verified directly"
        if cnf.names:
            rec["named"] = [f"{cnf.names.get(v, v)} -> {'-' if w < 0 else ''}{cnf.names.get(abs(w), abs(w))}"
                            for v, w in sorted(img.items())][:200]
        gen_records.append(rec)

    # ---- group structure
    cohorts = orbits_of(gens, sorted(primary))
    inter = interchangeable(sel, cohorts, args.pair_cap)
    vorder = verified_group_order(gens, primary, args.allow_negation, args.order_seconds)

    # ---- excluded families
    excluded = []
    if famset is not None:
        for t in all_tags:
            if t in famset:
                continue
            idx = [i for i, tt in enumerate(cnf.tags) if tt == t]
            fvars = set(abs(l) for i in idx for l in cnf.clauses[i])
            fprim = fvars & primary
            fother = fvars - primary
            cs = ClauseSet([cnf.clauses[i] for i in idx], [t] * len(idx))
            synt = [cs.check(img)[0] for img in gens]
            moved_in = set().union(*[set(img) for img in gens]) & fprim if gens else set()
            shared_with = []
            for t2 in all_tags:
                if t2 == t:
                    continue
                o_idx = [i for i, tt in enumerate(cnf.tags) if tt == t2]
                o_vars = set(abs(l) for i in o_idx for l in cnf.clauses[i]) - primary
                if o_vars & fother:
                    shared_with.append(t2 if t2 else UNTAGGED)
            excluded.append({"family": t if t else UNTAGGED, "clauses": len(idx),
                             "primary_vars": len(fprim), "primary_vars_moved": len(moved_in),
                             "other_vars": len(fother),
                             "counted_vars_only": bool(counted) and fprim <= counted,
                             "syntactically_invariant_under_all": all(synt) if gens else True,
                             "syntactically_invariant_count": sum(synt),
                             "other_vars_shared_with": shared_with})

    # ---- chains
    if args.gens:
        try:
            chosen = [int(x) for x in args.gens.split(",") if x.strip()]
        except ValueError:
            raise SymcheckError("--gens: comma list of generator indices")
        if any(not 0 <= c < len(gens) for c in chosen) or len(set(chosen)) != len(chosen):
            raise SymcheckError(f"--gens: indices must be distinct and in 0..{len(gens) - 1}")
    else:
        chosen = list(range(len(gens)))
    chains, chain_clauses, nv_out = build_chains(gens, chosen, vs, cnf.nv)
    flat = [c for cls in chain_clauses for c in cls]
    pos = cnf.nc + 1
    for ch, cls in zip(chains, chain_clauses):
        ch["first_clause"] = pos if cls else None
        pos += len(cls)
    output = None
    if args.emit_cnf:
        write_cnf(args.emit_cnf, nv_out, cnf.clauses + flat)
        back = read_cnf(args.emit_cnf, sidecars=False)          # self-check of what was written
        if back.nv != nv_out or back.clauses != cnf.clauses + flat:
            raise SymcheckError("internal error: the emitted CNF does not read back as input + chains")
        output = {"path": args.emit_cnf, "sha256": back.sha256, "nv": nv_out, "nc": back.nc,
                  "input_clauses": cnf.nc, "chain_clauses": len(flat), "aux_vars": nv_out - cnf.nv}

    # ---- split certificate
    split = None
    if args.split_cert:
        split = split_certificate(gens, primary, cohorts, sel, cnf.nv)
        if not split["checks"]["all_passed"]:
            raise SymcheckError("split certificate failed its own checks: " + "; ".join(split["checks"]["failures"][:5]))

    # ---- obligations
    fam_desc = "all clauses" if famset is None else \
        "families " + ", ".join(repr(t if t else UNTAGGED) for t in sorted(famset))
    obligations = [{
        "id": "O1", "kind": "lean (kernel-checkable)",
        "statement": f"Each generator maps the selected clause set onto itself: for each of the {len(gens)} "
                     f"generators in `generators`, renaming every literal of the selected clauses ({fam_desc}; "
                     f"{sel.size} clauses, {len(sel.mult)} distinct) by img gives the same multiset of clauses. "
                     "Kernel-checkable in Lean by SatEncodings' `symOK` on these clauses. Every generator moves "
                     "only primary variables and fixes all others.",
        "tool_check": f"passed for {len(gens)} of {len(gens)} reported generators "
                      f"({len(rejected)} candidates rejected and not reported)"}]
    for ex in excluded:
        if ex["primary_vars"] == 0:
            continue
        txt = (f"The meaning of family '{ex['family']}' is invariant under each generator: this family "
               f"({ex['clauses']} clauses, {ex['primary_vars']} primary and {ex['other_vars']} other variables) "
               "was NOT part of the symmetry computation, so the tool proves nothing about it. Show that for every "
               "generator g and every assignment x satisfying the family, some assignment that agrees with x o g on "
               "the primary variables also satisfies it (for a counter: 'at least k of the counted variables are "
               "true' is invariant under any permutation of the counted variables).")
        if ex["other_vars_shared_with"]:
            txt += (" Its non-primary variables also occur in " + ", ".join(ex["other_vars_shared_with"]) +
                    ", so the invariance must be shown for those families together.")
        obligations.append({
            "id": f"O2:{ex['family']}", "kind": "user (semantic)", "statement": txt,
            "tool_check": (f"syntactically invariant under {ex['syntactically_invariant_count']} of {len(gens)} "
                           "generators" + ("" if ex["syntactically_invariant_under_all"] else
                                           " (not all: e.g. its auxiliary variables are not symmetric), so a "
                                           "semantic argument is needed") +
                           (f"; mentions only counted variables among the primary ones" if ex["counted_vars_only"] else ""))})
    obligations.append({
        "id": "O3", "kind": "lean (theorem, proved once in SatEncodings)",
        "statement": "Coverage: by SatEncodings' lex-leader theorem (an assignment of minimal lexicographic code "
                     "among all models is <=_lex its image under every generator), the chains exclude no model "
                     f"class. The code is the values of the order variables ({len(vs)} variables, most significant "
                     "first, false < true); the theorem applies once O1, every O2 and O4 make the image of a model "
                     "under each generator again a model on the primary variables. Coverage rests on this theorem "
                     "alone and is never inferred from matching counts of models or representatives (rule C2).",
        "tool_check": "not checkable by the tool (a theorem)"})
    if counted is not None:
        okc = all(all(img.get(v, v) in counted for v in counted) for img in gens)
        obligations.append({
            "id": "O4", "kind": "checked by the tool (re-check in Lean)",
            "statement": f"Counter invariance: every generator maps the counted set {{{ranges_str(counted)}}} onto "
                         "itself with positive images, so a family that depends only on how many counted variables "
                         "are true keeps its meaning (the user must still show the counting family depends only on "
                         "that number: O2).",
            "tool_check": ("passed" if okc else "FAILED") + f" for {len(gens)} generators"})
    obligations.append({
        "id": "O5", "kind": "lean (regenerate and compare)",
        "statement": f"The emitted CNF is the input CNF ({cnf.nc} clauses, unchanged and in order) followed by "
                     "lex_chain(order, img_i, ebase_i) for the generators listed in `chains`, in that order, with "
                     f"ebase_0 = NV+1 = {cnf.nv + 1} and ebase_(i+1) = ebase_i + max(len(vs) - 1, 0), where vs = "
                     f"order.vars ({len(vs)} variables, after --max-chain); the auxiliary "
                     f"variables {cnf.nv + 1}..{nv_out} are fresh (they occur in no input clause).",
        "tool_check": "emitted file re-read and compared" if output else "no CNF emitted"})
    if split is not None:
        obligations.append({
            "id": "O6", "kind": "lean (kernel-checkable)",
            "statement": "Orbit split: for every primary variable v, sym[v] (a product of the generators) maps the "
                         "selected clause set onto itself and maps rep[orb[v]] to v; with O2 for sym[v], a claim "
                         "about rep[orb[v]] transfers to v.",
            "tool_check": f"passed for all {split['checks']['checked']} variables"})

    # ---- report
    report = {
        "tool": {"name": TOOL, "version": VERSION, "argv": getattr(args, "_argv", None)},
        "input": {"path": cnf.path, "sha256": cnf.sha256, "nv": cnf.nv, "nc": cnf.nc,
                  "tags": cnf.tag_source, "names": cnf.names_path, "families_present":
                      {(t if t else UNTAGGED): cnf.tags.count(t) for t in all_tags}},
        "selection": {"families": None if famset is None else sorted(t if t else UNTAGGED for t in famset),
                      "selected_clauses": sel.size, "distinct_selected_clauses": len(sel.mult),
                      "duplicate_clauses": sel.size - len(sel.mult),
                      "primary": ranges_str(primary), "primary_count": len(primary),
                      "counted": ranges_str(counted) if counted is not None else None,
                      "allow_negation": args.allow_negation, "fix_nonprimary": args.fix_nonprimary,
                      "excluded_families": excluded},
        "group": {"order": ginfo["order"], "generators": len(gens), "engine": ginfo["engine"],
                  "engine_generators": ginfo["generators"], "engine_exact": ginfo["exact"],
                  "graph": {"vertices": g.n, "edges": g.nedges, "cells": len(g.cells),
                            "orbits": ginfo["graph_orbits"]},
                  "engine_seconds": ginfo["wall_seconds"], "rejected": len(rejected),
                  "trivial_on_primary": trivial,
                  "verified_order": None if vorder is None else str(vorder),
                  "note": "order is the automorphism group of the coloured graph as the engine reports it "
                          "(it counts moves of non-primary variables too); verified_order is the order of the group "
                          "generated by the verified generators acting on the primary literals (Schreier-Sims; "
                          "null if it timed out)."},
        "generators": gen_records,
        "rejected": rejected,
        "cohorts": cohorts,
        "interchangeable": inter,
        "order": {"vars": vs, "full_length": len(order), "max_chain": args.max_chain,
                  "default": not args.order},
        "chains": chains,
        "chain_format": "lex_chain(vs, img, ebase): for q in 0..len(vs)-1 with x=vs[q], y=img[vs[q]], e_0=TRUE, "
                        "e_q=ebase+q-1: C1 [-e_q,-x,y]; if q+1<len(vs): C2 [-e_q,-x,-y,e_(q+1)], "
                        "C3 [-e_q,x,y,e_(q+1)]; dedupe literals, drop tautologies, sort by (abs(lit), lit). "
                        "Encodes x|vs <=_lex (x o pi)|vs, false < true.",
        "output": output,
        "obligations": obligations,
        "warnings": warnings,
        "seconds": None,
    }
    if cnf.names:
        report["names"] = {str(v): cnf.names.get(v) for v in sorted(primary) if cnf.names.get(v)}
    if split is not None:
        cert = {"format": "symcheck-split-cert/1",
                "convention": "sym[v] maps variable u to sym[v][u] (lists are indexed by DIMACS variable; index 0 "
                              "and non-primary indices are identity/null). sym[v] = g_(w[k-1]) o ... o g_(w[0]) for "
                              "w = words[v]: apply generator w[0] first. Orbits are numbered in order of their "
                              "smallest variable, rep[i] is that variable, and sym[v][rep[orb[v]]] == v.",
                "orbit_kind": "positive literals" if args.allow_negation else "variables",
                "input": report["input"], "selection": {k: report["selection"][k] for k in
                                                        ("families", "primary", "counted", "allow_negation")},
                "generators": [r["img"] for r in gen_records],
                "primary": sorted(primary)}
        cert.update(split)
        with open(args.split_cert, "w") as f:
            json.dump(cert, f, indent=1)
        report["split_cert"] = {"path": args.split_cert, "orbits": len(split["rep"]),
                                "checks": split["checks"]["all_passed"]}
    report["seconds"] = round(time.time() - t_start, 3)
    if args.emit_json:
        with open(args.emit_json, "w") as f:
            json.dump(report, f, indent=1)
    if not args.quiet:
        print_summary(report, cnf)
    return report


def print_summary(r, cnf):
    i, s, gr = r["input"], r["selection"], r["group"]
    print(f"{TOOL}: {i['path']}  NV={i['nv']} NC={i['nc']}  sha256 {i['sha256'][:16]}...")
    print(f"selection: {'all clauses' if s['families'] is None else 'families ' + ','.join(s['families'])} "
          f"({s['selected_clauses']} clauses, {s['duplicate_clauses']} duplicates); primary {s['primary']} "
          f"({s['primary_count']} vars); counted {s['counted'] or '-'}"
          f"{'; negation allowed' if s['allow_negation'] else ''}")
    print(f"graph: {gr['graph']['vertices']} vertices, {gr['graph']['edges']} edges, {gr['graph']['cells']} cells; "
          f"{gr['engine']}: |Aut| = {gr['order']}, {gr['engine_generators']} generators, {gr['engine_seconds']} s")
    print(f"verified: {gr['generators']} generators reported, {gr['rejected']} rejected, "
          f"{gr['trivial_on_primary']} trivial on primary; verified group order {gr['verified_order'] or '(timed out)'}")
    for rej in r["rejected"][:3]:
        print(f"  rejected {rej['source']}#{rej['source_index']}: {rej['reasons'][0]}")
    nontriv = [o for o in r["cohorts"] if len(o) > 1]
    print(f"cohorts (orbits of primary variables): {len(r['cohorts'])} orbits, {len(nontriv)} non-trivial, sizes "
          f"{sorted((len(o) for o in nontriv), reverse=True)[:12]}")
    ic = r["interchangeable"]
    print(f"interchangeable cohorts: {[ranges_str(c) for c in ic['cohorts']][:8]} ({ic['tests']} + "
          f"{ic['pairs_tested_directly']} transposition tests{', CAPPED' if ic['capped'] else ''})")
    nch = len(r["chains"])
    print(f"chains: {nch} over {len(r['order']['vars'])} order variables, "
          f"{sum(c['aux_vars'] for c in r['chains'])} aux vars, {sum(c['clauses'] for c in r['chains'])} clauses"
          + (f" -> {r['output']['path']} (NV={r['output']['nv']}, NC={r['output']['nc']})" if r["output"] else ""))
    if "split_cert" in r:
        print(f"split certificate: {r['split_cert']['path']} ({r['split_cert']['orbits']} orbits, checks passed)")
    print(f"obligations ({len(r['obligations'])}):")
    for o in r["obligations"]:
        print(f"  {o['id']} [{o['kind']}] {o['statement'][:110]}...")
    for w in r["warnings"]:
        print(f"warning: {w}")
    print(f"done in {r['seconds']} s")


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    args._argv = list(sys.argv[1:] if argv is None else argv)
    try:
        return run(args)
    except SymcheckError as e:
        if argv is not None:
            raise
        print(f"{TOOL}: error: {e}", file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main()
