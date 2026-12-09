#!/usr/bin/env python3
"""mkexamples.py: assemble GraphCert/Examples/{Petersen,Grotzsch}.lean from the certificates that
graphcert.py certify wrote to data/graphcert (it copies each proof's packed data under a new name).

    python3 tools/graphcert/mkexamples.py [OUT_DIR]      (default: GraphCert/Examples)
"""
import os, re, sys
HERE = os.path.dirname(os.path.realpath(__file__))
G = os.path.dirname(os.path.dirname(HERE))
EX = os.path.join(G, 'data', 'graphcert')
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(G, 'GraphCert', 'Examples')

def data(name, new):
    s = open(os.path.join(EX, name + '.lean')).read()
    m = re.search(r'(/-- Proof steps.*?\n)(def stepsD : List Nat := \[[^\]]*\])\n(noncomputable def steps : List Nat := [^\n]*)', s, re.S)
    doc, d, st = m.group(1), m.group(2), m.group(3)
    d = d.replace('def stepsD', 'def %sD' % new)
    st = st.replace('def steps ', 'def %s ' % new).replace(' stepsD', ' %sD' % new)
    doc = doc.replace('`steps`', '`%s`' % new)
    return doc + d + '\n' + st

def field(name, key):
    s = open(os.path.join(EX, name + '.lean')).read()
    return re.search(r'^def %s : [^\n]*' % key, s, re.M).group(0)

pet = open(os.path.join(HERE, 'templates', 'Petersen.lean.in')).read()
pet = pet.replace('@E@', field('PetersenChi', 'E')).replace('@COL@', field('PetersenChi', 'col').replace('def col', 'def col3'))
pet = pet.replace('@CHI@', data('PetersenChi', 'chiSteps')).replace('@ALPHA@', data('PetersenAlpha', 'alphaSteps'))
pet = pet.replace('@S@', field('PetersenAlpha', 'S').replace('def S', 'def indep4')).replace('@C5@', data('PetersenNoC5', 'noC5Steps'))
open(os.path.join(OUT, 'Petersen.lean'), 'w').write(pet)
gro = open(os.path.join(HERE, 'templates', 'Grotzsch.lean.in')).read()
gro = gro.replace('@E@', field('Grotzsch', 'E')).replace('@COL@', field('Grotzsch', 'col').replace('def col', 'def col4'))
gro = gro.replace('@CHI@', data('Grotzsch', 'chiSteps')).replace('@OMEGA@', data('GrotzschOmega', 'omegaSteps'))
open(os.path.join(OUT, 'Grotzsch.lean'), 'w').write(gro)
print('ok')
