#!/usr/bin/env python3
"""Worked example for SatCert: the CNF "the Paley graph on 17 vertices has 4 pairwise adjacent vertices".

CNF = SatEncodings.familyCNF 17 4 compat [] (conflict clauses for non-edges, no forbidden sets, Sinz's at-least-4
counter with base 17), written clause for clause as Lean generates it. Usage: python3 mk_paley17.py OUT.cnf
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.realpath(__file__)), '..'))
import satenc  # noqa: E402

if len(sys.argv) != 2:
    sys.exit('usage: mk_paley17.py OUT.cnf')
QR = {1, 2, 4, 8, 9, 13, 15, 16}


def compat(a, b):
    return ((a + 17 - b) % 17) in QR


F = satenc.family_cnf(17, 4, compat, [])
satenc.write_dimacs(sys.argv[1], F, comments=['Paley(17): 4 pairwise adjacent vertices (SatEncodings.familyCNF 17 4)'])
print('clauses', len(F))
