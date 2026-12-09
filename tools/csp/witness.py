#!/usr/bin/env python3
"""witness.py HOST CONDNAME [ARGS]: solve "Pol(HOST) |= condition" (conditions.py conventions), check the model, and
print Lean `def tab : List (List ℕ)` (entry code(xs) of row s = s(xs); code little-endian base nA, as CspPoly.code).
Check the table in Lean with `checkTab T C tab = true := by decide +kernel` (see CspPoly/Examples/C2ppHM4.lean)."""
import itertools, os, sys
HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, HERE)
import cspenc as E
import conditions as X

def main():
    host, name, args = sys.argv[1], sys.argv[2], sys.argv[3:]
    T, _, _ = X.template(host)
    C = X.named(name, args)
    res, nv, nc, tg, ts, vals = X.solve(T, C, 300)
    if res != 'SAT':
        raise SystemExit('not SAT: ' + res)
    ok, ops = X.decode_and_check(T, C, vals)
    if not ok:
        raise SystemExit('model check failed')
    rows = []
    for s, ar in enumerate(C.ar):
        row = [0] * (T.nA ** ar)
        for xs, b in ops[s].items():
            row[E.code(T.nA, xs)] = b
        rows.append(row)
    print('def tab : List (List ℕ) := [' + ',\n  '.join('[' + ', '.join(map(str, r)) + ']' for r in rows) + ']')

main()
