#!/usr/bin/env python3
"""Build the five libraries one module at a time, in dependency order, when memory is short.

Run from the repository root, after `lake exe cache get`:

    python3 scripts/build_sequential.py           # build every module of the five libraries, one after another
    python3 scripts/build_sequential.py --list    # only print the modules in the order they would be built

`lake build` starts one Lean process per module and builds independent modules at the same time. Each process
needs 5.5 to 7 GB here (most of it for Mathlib), so a parallel build of this repository can need several times
that. This script runs `lake build +MODULE` for one module after another, in an order where every module comes after
the modules it imports, so only one Lean process of this repository runs at a time. Afterwards `lake build` has
nothing left to do. Needs only the Python standard library.
"""
import os
import re
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ["SatCert", "CertCheck", "GraphCert", "CspPoly", "PSDCert"]


def modules():
    """Every module of the five libraries, with the modules of the same libraries it imports."""
    found = {}
    for lib in LIBS:
        files = [lib + ".lean"]
        for folder, _, names in os.walk(os.path.join(ROOT, lib)):
            files += [os.path.relpath(os.path.join(folder, n), ROOT) for n in names if n.endswith(".lean")]
        for f in files:
            name = f[:-len(".lean")].replace(os.sep, ".")
            with open(os.path.join(ROOT, f), encoding="utf-8") as fh:
                imports = re.findall(r"^import\s+(\S+)", fh.read(), re.M)
            found[name] = [i for i in imports if i.split(".")[0] in LIBS]
    return found


def build_order(found):
    """The modules sorted so that every module comes after the ones it imports."""
    order, done = [], set()

    def visit(name, path):
        if name in done:
            return
        if name in path:
            raise SystemExit("import cycle through " + name)
        for dep in found[name]:
            visit(dep, path | {name})
        done.add(name)
        order.append(name)

    for name in sorted(found):
        visit(name, frozenset())
    return order


def main():
    order = build_order(modules())
    if "--list" in sys.argv[1:]:
        print("\n".join(order))
        return 0
    start = time.time()
    for i, name in enumerate(order, 1):
        t0 = time.time()
        run = subprocess.run(["lake", "build", "+" + name], cwd=ROOT)
        print(f"[{i}/{len(order)}] {name}: {'ok' if run.returncode == 0 else 'FAILED'} ({time.time() - t0:.0f} s)",
              flush=True)
        if run.returncode != 0:
            return run.returncode
    print(f"built {len(order)} modules in {(time.time() - start) / 60:.1f} min")
    return 0


if __name__ == "__main__":
    sys.exit(main())
