#!/usr/bin/env python3
"""run_case.py CASE [--out DIR] [--cap S] [--rounds K] [--no-amo]

Pipeline for one non-existence case (all solver work outside the trusted base):
  1. full CNF of the encoding (cspenc.reasons), with the reason of every clause;
  2. CaDiCaL --lrat with a time limit of --cap seconds (prefixed by $CSP_SOLVER_PREFIX if set, e.g. a job-queue command);
  3. lrat-trim; the original clauses used as hints form the core; the core CNF keeps their reasons;
  4. repeat on the core (--rounds, default 2), then cake_lpr must print `s VERIFIED UNSAT` on the final core;
  5. lrat2lean.py writes the proof steps; the Lean file lists the core reasons and states the theorem.
Outputs in DIR (default ./work/<CASE>): full.cnf, core*.cnf, *.trim.lrat, reasons.json, cert.lean (a Lean module that
imports CspPoly.Basic), summary.json. Exit 0 iff UNSAT and verified; exit 10 if SAT (model in model.txt).
Binaries cadical, lrat-trim and cake_lpr come from $CSP_SATBIN if set, else from PATH.
"""
import json
import os
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, HERE)
import cspenc as E  # noqa: E402
import cases as CASES  # noqa: E402

SAT = os.path.join(os.path.dirname(HERE), 'sat')


def satbin(name):
    d = os.environ.get('CSP_SATBIN')
    return os.path.join(d, name) if d else name


def run(cmd, out=None, check_codes=(0,), err=None):
    t0 = time.time()
    with open(out, 'w') if out else open(os.devnull, 'w') as fo:
        if err:
            with open(err, 'w') as fe:
                p = subprocess.run(cmd, stdout=fo, stderr=fe)
        else:
            p = subprocess.run(cmd, stdout=fo, stderr=subprocess.STDOUT)
    if p.returncode not in check_codes:
        raise SystemExit('command failed (%d): %s' % (p.returncode, ' '.join(cmd)))
    return p.returncode, time.time() - t0


def solve(cnf, lrat, outp, args):
    pre = shlex.split(os.environ.get('CSP_SOLVER_PREFIX', ''))
    cmd = pre + [satbin('cadical'), '-q', '-t', str(args.cap), '--lrat', cnf, lrat]
    rc, dt = run(cmd, outp, check_codes=(10, 20, 0, 124))
    txt = open(outp).read()
    if 's UNSATISFIABLE' in txt:
        return 'UNSAT', dt
    if 's SATISFIABLE' in txt:
        return 'SAT', dt
    return 'UNKNOWN', dt


def hints_used(cnf_n, trim_lrat):
    sys.path.insert(0, SAT)
    import lrat2lean  # noqa: E402
    used = set()
    for st in lrat2lean.read_lrat(trim_lrat):
        if st[0] == 'a':
            for h in st[3]:
                if 0 < h <= cnf_n:
                    used.add(h)
                elif h < 0:
                    raise SystemExit('RAT hint in proof')
    return sorted(used)


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('case')
    ap.add_argument('--out')
    ap.add_argument('--cap', type=int, default=600)
    ap.add_argument('--rounds', type=int, default=2)
    ap.add_argument('--no-amo', action='store_true')
    args = ap.parse_args()
    case = CASES.get(args.case)
    T, C = case['T'], case['C']
    wd = args.out or os.path.join(os.getcwd(), 'work', args.case)
    os.makedirs(wd, exist_ok=True)
    summ = {'case': args.case, 'start_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}
    amo = not args.no_amo
    nv, nc = E.write_dimacs(os.path.join(wd, 'full.cnf'), T, C, E.reasons_iter(T, C, amo=amo))
    summ['full'] = {'vars': nv, 'clauses': nc}
    print('full CNF: %d vars, %d clauses' % (nv, nc), flush=True)
    res, dt = solve(os.path.join(wd, 'full.cnf'), os.path.join(wd, 'full.lrat'), os.path.join(wd, 'full.out'), args)
    summ['full']['result'], summ['full']['solve_s'] = res, round(dt, 2)
    print('full solve: %s in %.1f s' % (res, dt), flush=True)
    if res != 'UNSAT':
        if res == 'SAT':
            lines = [l for l in open(os.path.join(wd, 'full.out')) if l.startswith('v ')]
            open(os.path.join(wd, 'model.txt'), 'w').writelines(lines)
        json.dump(summ, open(os.path.join(wd, 'summary.json'), 'w'), indent=1)
        sys.exit(10 if res == 'SAT' else 3)
    cur_cnf, cur_rs, tag = os.path.join(wd, 'full.cnf'), None, 'full'
    for k in range(args.rounds):
        trim = os.path.join(wd, tag + '.trim.lrat')
        run([satbin('lrat-trim'), '-q', cur_cnf, os.path.join(wd, tag + '.lrat'), trim], check_codes=(20, 0))
        if cur_rs is None:
            used = hints_used(nc, trim)
            core_rs = E.pick(E.reasons_iter(T, C, amo=amo), used)
        else:
            used = hints_used(len(cur_rs), trim)
            core_rs = [cur_rs[i - 1] for i in used]
        ntag = 'core%d' % (k + 1)
        ncnf = os.path.join(wd, ntag + '.cnf')
        nv2, nc2 = E.write_dimacs(ncnf, T, C, core_rs)
        res2, dt2 = solve(ncnf, os.path.join(wd, ntag + '.lrat'), os.path.join(wd, ntag + '.out'), args)
        print('%s: %d clauses, %s in %.1f s' % (ntag, nc2, res2, dt2), flush=True)
        summ[ntag] = {'clauses': nc2, 'result': res2, 'solve_s': round(dt2, 2)}
        if res2 != 'UNSAT':
            raise SystemExit('core is not UNSAT?')
        cur_cnf, cur_rs, tag = ncnf, core_rs, ntag
    trim = os.path.join(wd, tag + '.trim.lrat')
    run([satbin('lrat-trim'), '-q', cur_cnf, os.path.join(wd, tag + '.lrat'), trim], check_codes=(20, 0))
    rc, dt = run([satbin('cake_lpr'), cur_cnf, trim], os.path.join(wd, 'cake.out'))
    ok = any(l.strip() == 's VERIFIED UNSAT' for l in open(os.path.join(wd, 'cake.out')))
    summ['cake_lpr'] = 's VERIFIED UNSAT' if ok else 'REJECTED'
    print('cake_lpr:', summ['cake_lpr'], flush=True)
    if not ok:
        sys.exit(4)
    data = os.path.join(wd, 'steps.data.lean')
    run([sys.executable, '-I', os.path.join(SAT, 'lrat2lean.py'), cur_cnf, trim, 'steps'], data, err=data + '.err')
    json.dump([list(map(lambda x: list(x) if isinstance(x, tuple) else x, r)) for r in cur_rs],
              open(os.path.join(wd, 'reasons.json'), 'w'))
    # the Lean certificate section
    ns = case['ns']
    out = ['import CspPoly.Basic', '', 'namespace ' + ns, '', 'open CspPoly', '', case['lean_defs'].strip(), '',
           'def rs : List Reason := [' + ',\n  '.join(E.lean_reason(r) for r in cur_rs) + ']', '']
    out.append(open(data).read().strip())
    out += ['', 'set_option maxHeartbeats 0 in',
            'theorem rs_valid : rs.all (fun r => r.valid T C) = true := by decide +kernel', '',
            'set_option maxHeartbeats 0 in',
            'theorem rs_cert : SatGlue.checkL (rs.map (fun r => r.clause T C)) steps = true := by decide +kernel', '',
            'theorem rs_unsat : SatEncodings.Unsat (rs.map (fun r => r.clause T C)) :=',
            '  SatGlue.checkL_sound _ steps rs_cert', '',
            case['lean_main'].strip(), '', 'end ' + ns, '']
    open(os.path.join(wd, 'cert.lean'), 'w').write('\n'.join(out))
    summ['core_reasons'] = len(cur_rs)
    summ['end_utc'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    json.dump(summ, open(os.path.join(wd, 'summary.json'), 'w'), indent=1)
    print(json.dumps(summ))


if __name__ == '__main__':
    main()
