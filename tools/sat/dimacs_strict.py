"""dimacs_strict.py: one strict DIMACS CNF reader for the tools that turn a CNF file into Lean data (lrat2lean.py).

Refuse anything unrecognised. Lenient readers disagree on edge cases: a lone carriage return inside a comment line
ends the line for Python's universal newlines but not for DIMACS readers, and a second `p` line can silently replace
the header, so a crafted file that a solver reads as satisfiable could be certified as a different, unsatisfiable
formula. This reader accepts only the plain format solvers agree on:

- Header and clause lines are ASCII; comment lines may hold any text (e.g. UTF-8 names). The only control byte
  allowed inside a line is TAB. Lines end at LF; one CR right before the LF is dropped (CRLF files read the same as
  LF files); a CR anywhere else is refused, in comments too.
- A line whose first non-blank byte is `c` is a comment (the whole line). Blank lines are ignored.
- Exactly one header `p cnf V C`: four tokens, V and C written as plain non-negative integers, before any clause.
- Clause tokens are separated by spaces or TABs and match `0|-?[1-9][0-9]*`; `0` ends a clause. A clause may span
  lines and a line may hold several clauses (clause k is the k-th `0`-terminated clause of the file).
- Every |literal| <= V, exactly C clauses, and the file does not end inside a clause.
- A SATLIB `%` trailer is refused (remove it).

    read(path) -> (nvars, clauses)      clauses: lists of non-zero ints, in file order
    count(path) -> number of clauses
"""
import re

_TOKEN = re.compile(rb'(?:0|-?[1-9][0-9]*)\Z')
_COUNT = re.compile(rb'(?:0|[1-9][0-9]*)\Z')
_BAD = re.compile(rb'[^\x09\x20-\x7e]')               # header and clause lines: ASCII text and TAB only
_CTRL = re.compile(rb'[\x00-\x08\x0a-\x1f\x7f]')        # comment lines: any text (UTF-8 names...), no control bytes


def _fail(path, lineno, why):
    raise ValueError('dimacs: %s line %d: %s' % (path, lineno, why))


def read(path):
    with open(path, 'rb') as f:
        data = f.read()
    lines = data.split(b'\n')
    header = None
    clauses, cur = [], []
    for i, line in enumerate(lines, 1):
        if line.endswith(b'\r'):
            line = line[:-1]
        s = line.strip(b' \t')
        m = (_CTRL if s[:1] == b'c' else _BAD).search(line)
        if m:
            _fail(path, i, 'byte 0x%02x is not allowed (ASCII text, TAB the only control byte; a CR only before LF; '
                  'other text only in comment lines)' % m.group(0)[0])
        if not s:
            continue
        if s[:1] == b'c':
            continue
        if s[:1] == b'%':
            _fail(path, i, "a SATLIB '%' trailer: remove it")
        toks = [t for t in re.split(rb'[ \t]+', s) if t]
        if toks[0] == b'p':
            if header is not None:
                _fail(path, i, 'a second header line')
            if cur or clauses:
                _fail(path, i, 'the header comes after a clause')
            if len(toks) != 4 or toks[1] != b'cnf' or not (_COUNT.match(toks[2]) and _COUNT.match(toks[3])):
                _fail(path, i, "the header must be 'p cnf V C' with V and C plain non-negative integers")
            header = (int(toks[2]), int(toks[3]))
            continue
        if header is None:
            _fail(path, i, 'a clause before the header')
        for t in toks:
            if not _TOKEN.match(t):
                _fail(path, i, 'token %r is not a DIMACS literal' % t.decode('ascii'))
            v = int(t)
            if v == 0:
                clauses.append(cur)
                cur = []
            else:
                if abs(v) > header[0]:
                    _fail(path, i, 'literal %d exceeds the header\'s %d variables' % (v, header[0]))
                cur.append(v)
    if header is None:
        raise ValueError('dimacs: %s: no header' % path)
    if cur:
        raise ValueError('dimacs: %s ends inside a clause' % path)
    if len(clauses) != header[1]:
        raise ValueError('dimacs: %s: the header says %d clauses, the file has %d' % (path, header[1], len(clauses)))
    return header[0], clauses


def count(path):
    return len(read(path)[1])
