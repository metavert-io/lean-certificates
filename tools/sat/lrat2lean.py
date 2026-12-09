#!/usr/bin/env python3
"""lrat2lean.py: a trimmed LRAT proof as Lean data for SatGlue.checkL (SatCert.KernelLrat + SatCert.Glue).

    python3 lrat2lean.py CNF PROOF.lrat NAME [--per N] > NAME.data.lean
    python3 lrat2lean.py CNF PROOF.lrat NAME --segments H --cnf-name F > NAME.data.lean

With --segments H (segmented replay, SatCert.GlueSeg): the steps are cut into segments of about H hints; for each
boundary the interface clauses (derived before it, used after it) are written explicitly as `i, k, l1 .. lk`; the
output defines the segment data, one `theorem NAME_segJ : SatGlue.checkSegL F … = true := by decide +kernel` per
middle segment, `NAME_fin` for the last, and `theorem NAME_unsat : SatEncodings.Unsat F` chaining them. Each segment
is its own declaration, so the kernel's memory is released in between (about 0.17 MB per hint, measured).

The CNF's clause j (1-based, DIMACS order) keeps identifier j. Proof additions get the implicit identifiers
|F| + 1, |F| + 2, ... in order (hints are renamed to match); deletions are dropped. Each step is written as
`k, l1 .. lk, m, h1 .. hm` (literal v -> 2v, -v -> 2v+1), all steps concatenated, packed into w-bit fields,
`per` fields per hex chunk (KernelLrat's `unpackC w per n`). The output defines

    def <NAME>D : List Nat := [chunks]
    noncomputable def <NAME> : List Nat := KernelLrat.unpackC w per n <NAME>D

and prints statistics to stderr. The kernel then checks `SatGlue.checkL F <NAME> = true` against the CNF `F`
that Lean generates itself, so this script, the solver and lrat-trim are all outside the trusted base.
Reads binary or ASCII LRAT. RAT steps (negative hints) are rejected: the kernel checker is RUP-only.
"""
import sys


def read_cnf_count(path):
    """The number of clauses (k-th 0-terminated clause = id k), read strictly by dimacs_strict.py (a line count would
    miss clauses spanning lines and read a lone CR in a comment as a line break)."""
    import importlib.util
    import os
    spec = importlib.util.spec_from_file_location(
        'dimacs_strict', os.path.join(os.path.dirname(os.path.realpath(__file__)), 'dimacs_strict.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.count(path)


def _varint(b, i):
    x = 0
    s = 0
    while True:
        if i >= len(b):
            raise ValueError('truncated binary LRAT at byte %d' % i)
        c = b[i]
        i += 1
        x |= (c & 0x7f) << s
        s += 7
        if c < 0x80:
            break
    return (x >> 1) * (-1 if x & 1 else 1), i


def read_lrat(path):
    """Yield ('a', id, lits, hints) and ('d', ids) steps."""
    b = open(path, 'rb').read()
    if not b:
        return []
    binary = b[0] in (ord('a'), ord('d')) and not b[:1].isdigit()
    steps = []
    if binary:
        i = 0
        while i < len(b):
            t = b[i]
            i += 1
            if t == ord('a'):
                cid, i = _varint(b, i)
                lits, hints = [], []
                while True:
                    x, i = _varint(b, i)
                    if x == 0:
                        break
                    lits.append(x)
                while True:
                    x, i = _varint(b, i)
                    if x == 0:
                        break
                    hints.append(x)
                steps.append(('a', cid, lits, hints))
            elif t == ord('d'):
                ids = []
                while True:
                    x, i = _varint(b, i)
                    if x == 0:
                        break
                    ids.append(x)
                steps.append(('d', ids))
            else:
                raise ValueError('bad binary LRAT byte %r at %d' % (t, i - 1))
    else:
        for line in b.decode().splitlines():
            t = line.split()
            if not t or t[0] == 'c':
                continue
            if len(t) > 1 and t[1] == 'd':
                steps.append(('d', [int(x) for x in t[2:-1]]))
                continue
            cid = int(t[0])
            z = t.index('0', 1)
            lits = [int(x) for x in t[1:z]]
            hints = [int(x) for x in t[z + 1:-1]]
            steps.append(('a', cid, lits, hints))
    return steps


def enc(l):
    return 2 * l if l > 0 else 2 * (-l) + 1


def build_steps(cnf, proof):
    """The proof steps with implicit identifiers: list of (lits, hints), hints renamed; and the clause count."""
    nc = read_cnf_count(cnf)
    ren = {}
    out = []
    for st in read_lrat(proof):
        if st[0] != 'a':
            continue
        _, cid, lits, hints = st
        if any(h < 0 for h in hints):
            raise ValueError('RAT hints are not supported by the kernel checker')
        mapped = []
        for h in hints:
            if h <= nc:
                mapped.append(h)
            elif h in ren:
                mapped.append(ren[h])
            else:
                raise ValueError('hint %d refers to an unknown clause' % h)
        ren[cid] = nc + 1 + len(out)
        out.append(([enc(l) for l in lits], mapped))
        if not lits:
            break
    if not out or out[-1][0]:
        raise ValueError('the proof does not derive the empty clause')
    return nc, out


def segments(nc, steps, H):
    """Cut points by hint count; for each boundary the interface (ids derived before, used after)."""
    cuts = [0]
    acc = 0
    for idx, (lits, hints) in enumerate(steps):
        acc += len(hints)
        if acc >= H and idx + 1 < len(steps):
            cuts.append(idx + 1)
            acc = 0
    cuts.append(len(steps))
    # last use of every derived id
    last_use = {}
    for idx, (lits, hints) in enumerate(steps):
        for h in hints:
            if h > nc:
                last_use[h] = idx
    segs = []
    for j in range(len(cuts) - 1):
        a, b = cuts[j], cuts[j + 1]
        out_ids = sorted(d for d, u in last_use.items() if d <= nc + b and u >= b)
        segs.append((a, b, out_ids))
    return segs


def emit_segmented(name, cnf, proof, H, fname, per=None):
    nc, steps = build_steps(cnf, proof)
    segs = segments(nc, steps, H)
    L = []
    def lemdata(ids):
        xs = []
        for d in ids:
            lits = steps[d - nc - 1][0]
            xs += [d, len(lits)] + lits
        return xs
    def put(dname, xs):
        if not xs:
            L.append('def %s : List Nat := []' % dname)
            return
        w, pr, chunks = pack(xs, per)
        L.append('def %sD : List Nat := [%s]' % (dname, ',\n  '.join(hex(c) for c in chunks)))
        L.append('noncomputable def %s : List Nat := KernelLrat.unpackC %d %d %d %sD' % (dname, w, pr, len(xs), dname))
    total = 0
    for j, (a, b, out_ids) in enumerate(segs):
        flat = []
        nh = 0
        for lits, hints in steps[a:b]:
            flat += [len(lits)] + lits + [len(hints)] + hints
            nh += len(hints)
        total += nh
        L.append('/-- Segment %d of `%s`: steps %d..%d (%d hints), start id %d; interface out: %d clauses. -/'
                 % (j, name, a, b - 1, nh, nc + 1 + a, len(out_ids)))
        put('%s_s%d' % (name, j), flat)
        if j + 1 < len(segs):
            put('%s_l%d' % (name, j), lemdata(out_ids))
        L.append('')
    lem = lambda j: '[]' if j < 0 else '%s_l%d' % (name, j)
    for j, (a, b, out_ids) in enumerate(segs):
        if j + 1 < len(segs):
            L.append('theorem %s_seg%d : SatGlue.checkSegL %s %s %s_s%d %d %s_l%d = true := by decide +kernel'
                     % (name, j, fname, lem(j - 1), name, j, nc + 1 + a, name, j))
        else:
            L.append('theorem %s_fin : SatGlue.checkFinL %s %s %s_s%d %d = true := by decide +kernel'
                     % (name, fname, lem(j - 1), name, j, nc + 1 + a))
    L.append('')
    L.append('theorem %s_unsat : SatEncodings.Unsat %s := by' % (name, fname))
    L.append('  intro τ hF')
    prev = 'SatGlue.nil_sat τ'
    for j, (a, b, out_ids) in enumerate(segs):
        if j + 1 < len(segs):
            L.append('  have h%d := SatGlue.checkSegL_sound %s %s %s_s%d %d %s_l%d %s_seg%d τ hF (%s)'
                     % (j, fname, lem(j - 1), name, j, nc + 1 + a, name, j, name, j, prev))
            prev = 'h%d' % j
        else:
            L.append('  exact SatGlue.checkFinL_sound %s %s %s_s%d %d %s_fin τ hF (%s)'
                     % (fname, lem(j - 1), name, j, nc + 1 + a, name, prev))
    print('\n'.join(L))
    print('%s: clauses=%d steps=%d hints=%d segments=%d interface sizes=%s' % (
        name, nc, len(steps), total, len(segs), [len(o) for _, _, o in segs[:-1]]), file=sys.stderr)


def build(cnf, proof):
    nc = read_cnf_count(cnf)
    ren = {}
    flat = []
    nsteps = nhints = 0
    last_empty = False
    for st in read_lrat(proof):
        if st[0] != 'a':
            continue
        _, cid, lits, hints = st
        if any(h < 0 for h in hints):
            raise ValueError('RAT hints are not supported by the kernel checker')
        mapped = []
        for h in hints:
            if h <= nc:
                mapped.append(h)
            elif h in ren:
                mapped.append(ren[h])
            else:
                raise ValueError('hint %d refers to an unknown clause' % h)
        ren[cid] = nc + 1 + nsteps
        nsteps += 1
        nhints += len(hints)
        flat += [len(lits)] + [enc(l) for l in lits] + [len(mapped)] + mapped
        last_empty = (len(lits) == 0)
        if last_empty:
            break
    if not last_empty:
        raise ValueError('the proof does not derive the empty clause')
    return nc, flat, nsteps, nhints


def pack(xs, per=None):
    w = max(1, max(xs).bit_length())
    per = per or max(1, 2000 // w)
    chunks = []
    for a in range(0, len(xs), per):
        v = 0
        for j, x in enumerate(xs[a:a + per]):
            v |= x << (w * j)
        chunks.append(v)
    return w, per, chunks


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    per = None
    if '--per' in sys.argv:
        per = int(sys.argv[sys.argv.index('--per') + 1])
        args = [a for a in args if a != str(per)]
    if '--segments' in sys.argv:
        H = int(sys.argv[sys.argv.index('--segments') + 1])
        fname = sys.argv[sys.argv.index('--cnf-name') + 1] if '--cnf-name' in sys.argv else 'F'
        args = [a for a in args if a not in (str(H), fname)]
        emit_segmented(args[2], args[0], args[1], H, fname, per)
        return
    cnf, proof, name = args[0], args[1], args[2]
    nc, flat, nsteps, nhints = build(cnf, proof)
    w, per, chunks = pack(flat, per)
    print('/-- Proof steps of `%s` (%d steps, %d hints; CNF %d clauses), packed %d bits x %d per chunk. -/'
          % (name, nsteps, nhints, nc, w, per))
    print('def %sD : List Nat := [%s]' % (name, ',\n  '.join(hex(c) for c in chunks)))
    print('noncomputable def %s : List Nat := KernelLrat.unpackC %d %d %d %sD' % (name, w, per, len(flat), name))
    print('%s: clauses=%d steps=%d hints=%d fields=%d width=%d chunks=%d' % (
        name, nc, nsteps, nhints, len(flat), w, len(chunks)), file=sys.stderr)


if __name__ == '__main__':
    main()
