#!/usr/bin/env python3
"""Print the axioms of the headline theorems and fail on anything nonstandard.

Run from the repository root after `lake build`:

    python3 scripts/check_axioms.py              # every target below
    python3 scripts/check_axioms.py GraphCert    # only targets whose module contains this text

Targets are grouped by module; for each group the script writes a small Lean file that imports the module and runs
`#print axioms` on each theorem, runs it with `lake env lean`, and accepts only propext, Classical.choice and
Quot.sound. `sorryAx`, a new `axiom`, or the axiom that `native_decide` and `bv_decide` add for a compiled evaluation
(`Lean.ofReduceBool` in older Lean versions) would appear in the list and fail the check.
"""
import os
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

TARGETS = {
    "SatCert": ["KernelLrat.check_sound", "KernelLrat.checkI_sound", "SatGlue.checkL_sound", "SatGlue.checkSegL_sound",
                "SatGlue.checkFinL_sound", "SatEncodings.card_lt_of_unsat", "SatEncodings.card_lt_of_unsat_lex",
                "SatEncodings.card_lt_of_unsat_p", "SatEncodings.card_lt_of_unsat_d", "SatEncodings.exists_lexLeader",
                "SatEncodings.reachClauses_extend", "SatEncodings.walkClauses_complete"],
    "SatCert.Examples.Paley17Sym": ["SatCert.Examples.Paley17.cliqueFree4", "SatCert.Examples.Paley17Sym.cliqueFree4'"],
    "SatCert.Examples.Paley17Seg": ["SatCert.Examples.Paley17Seg.cap"],
    "CertCheck.Examples": ["CertCheck.of_orbit_reps", "CertCheck.forall_distinct_of_sorted",
                           "CertCheck.Examples.noThreeCollinear", "CertCheck.Examples.sumTwoSquares_mod101"],
    "GraphCert": ["GraphCert.chromaticNumber_eq_of_checkL", "GraphCert.not_colorable_of_unsat",
                  "GraphCert.isEmpty_hom_of_checkL", "GraphCert.indepNum_eq_of_checkL", "GraphCert.cliqueNum_eq_of_checkL",
                  "GraphCert.not_perfectMatching_of_barrierOK", "GraphCert.exists_perfectMatching_of_pmOK"],
    "GraphCert.Examples.Petersen": ["GraphCert.Examples.Petersen.chromaticNumber_eq",
                                    "GraphCert.Examples.Petersen.indepNum_eq", "GraphCert.Examples.Petersen.no_hom_C5",
                                    "GraphCert.Examples.Petersen.kneser_chromaticNumber",
                                    "GraphCert.Examples.Petersen.kneser_indepNum"],
    "GraphCert.Examples.Grotzsch": ["GraphCert.Examples.Grotzsch.chromaticNumber_eq",
                                    "GraphCert.Examples.Grotzsch.cliqueNum_eq",
                                    "GraphCert.Examples.Grotzsch.cliqueFree_three"],
    "GraphCert.Examples.NoMatching": ["GraphCert.Examples.NoMatching.no_perfectMatching",
                                      "GraphCert.Examples.NoMatching.claw_no_perfectMatching"],
    "CspPoly": ["CspPoly.not_solves", "CspPoly.no_pol_of_unsat", "CspPoly.solves_of_checkTab",
                "CspPoly.exists_pol_of_checkTab"],
    "CspPoly.Examples.K3Siggers4": ["CspPoly.Examples.K3Siggers4.main"],
    "CspPoly.Examples.K3Siggers6": ["CspPoly.Examples.K3Siggers6.main"],
    "CspPoly.Examples.K3K4Olsak": ["CspPoly.Examples.K3K4Olsak.main"],
    "CspPoly.Examples.K3K5Olsak": ["CspPoly.Examples.K3K5Olsak.main"],
    "CspPoly.Examples.C5K3Olsak": ["CspPoly.Examples.C5K3Olsak.main"],
    "CspPoly.Examples.C202NotHM4": ["CspPoly.Examples.C202NotHM4.main"],
    "CspPoly.Examples.C2ppHM4": ["CspPoly.Examples.C2ppHM4.main"],
    "CspPoly.Examples.C202NotSigmaC3": ["CspPoly.Examples.C202NotSigmaC3.main"],
    "PSDCert": ["PSDCert.checkPsatzN_sound", "PSDCert.posSemidef_of_checkLDL", "PSDCert.posDef_of_checkLDLPD",
                "PSDCert.posSemidef_of_checkCholDDZ", "PSDCert.theta_bound", "PSDCert.inner_nonneg"],
    "PSDCert.Examples.Quartic": ["PSDCert.Examples.Quartic.cert_nonneg"],
    "PSDCert.Examples.AmGm2": ["PSDCert.Examples.AmGm2.cert_nonneg"],
    "PSDCert.Examples.AmGm4": ["PSDCert.Examples.AmGm4.cert_nonneg"],
    "PSDCert.Examples.AmGm3Orthant": ["PSDCert.Examples.AmGm3Orthant.cert_nonneg"],
    "PSDCert.Examples.Schur": ["PSDCert.Examples.Schur.schur"],
    "PSDCert.Examples.Motzkin": ["PSDCert.Examples.Motzkin.motzkin"],
    "PSDCert.Examples.Bernstein": ["PSDCert.Examples.Bernstein.on_box"],
    "PSDCert.Examples.ThetaC5": ["PSDCert.Examples.ThetaC5.cycleGraph_five"],
    "PSDCert.Examples.ThetaC5xC5": ["PSDCert.Examples.ThetaC5xC5.indep_card_le_five"],
    "PSDCert.Examples.ThetaC5xC5Chol": ["PSDCert.Examples.ThetaC5xC5Chol.indep_card_le_five"],
    "PSDCert.Examples.PepGradientDescent": ["PSDCert.Examples.PepGradientDescent.gd_unit_two"],
}


def check_module(module, theorems):
    lines = [f"import {module}", ""]
    for i, thm in enumerate(theorems):
        lines += [f'#print "AXIOM_REPORT_{i}"', f"#print axioms {thm}"]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
        path = f.name
    try:
        run = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True, cwd=ROOT)
    finally:
        os.unlink(path)
    log = run.stdout + run.stderr
    results = []
    if run.returncode != 0 or re.search(r":\d+:\d+: error", log):
        return [(thm, False, "does not compile:\n" + log[-3000:]) for thm in theorems]
    for i, thm in enumerate(theorems):
        start = log.find(f"AXIOM_REPORT_{i}")
        end = log.find(f"AXIOM_REPORT_{i + 1}") if i + 1 < len(theorems) else len(log)
        part = log[start:end] if start >= 0 else ""
        name = re.escape("'" + thm + "'")
        if re.search(name + r" does not depend on any axioms", part):
            results.append((thm, True, "no axioms"))
            continue
        m = re.search(name + r" depends on axioms: \[(.*?)\]", part, re.S)
        if not m:
            results.append((thm, False, "no axiom report:\n" + part[-1500:]))
            continue
        axioms = [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
        bad = sorted(set(axioms) - ALLOWED)
        text = "[" + ", ".join(axioms) + "]"
        results.append((thm, not bad, text if not bad else text + "  NOT ALLOWED: " + ", ".join(bad)))
    return results


def main():
    only = sys.argv[1:]
    groups = [(m, t) for m, t in TARGETS.items() if not only or any(o in m for o in only)]
    if not groups:
        print("no target matches", only)
        return 2
    total = failed = 0
    for module, theorems in groups:
        for thm, ok, detail in check_module(module, theorems):
            print(f"{'ok  ' if ok else 'FAIL'} {thm:58} {detail}", flush=True)
            total += 1
            failed += not ok
    print(f"\n{total - failed} of {total} theorems use only propext, Classical.choice, Quot.sound.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
