#!/usr/bin/env python3
"""Tests for tools/sat/dimacs_strict.py.  python3 tools/sat/test/test_dimacs_strict.py"""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import dimacs_strict  # noqa: E402


def write(data):
    fd, p = tempfile.mkstemp(suffix='.cnf')
    with os.fdopen(fd, 'wb') as f:
        f.write(data)
    return p


class DimacsStrictTests(unittest.TestCase):
    def ok(self, data):
        p = write(data)
        try:
            return dimacs_strict.read(p)
        finally:
            os.remove(p)

    def bad(self, data, fragment):
        p = write(data)
        try:
            with self.assertRaises(ValueError) as cm:
                dimacs_strict.read(p)
            self.assertIn(fragment, str(cm.exception))
        finally:
            os.remove(p)

    def test_plain_file(self):
        self.assertEqual(self.ok(b'c hello\np cnf 3 2\n1 -2 0\n3 0\n'), (3, [[1, -2], [3]]))

    def test_crlf_reads_like_lf(self):
        self.assertEqual(self.ok(b'c x\r\np cnf 2 2\r\n1 2 0\r\n-1 0\r\n'), (2, [[1, 2], [-1]]))

    def test_lone_cr_in_a_comment_is_refused(self):
        # the review's crafted file: Python's universal newlines read clauses hidden after the CR; DIMACS readers don't
        self.bad(b'p cnf 2 1\nc note\r1 0\n-1 0\n2 0\n', 'byte 0x0d')

    def test_second_header_is_refused(self):
        self.bad(b'p cnf 1 1\n1 0\np cnf 1 2\n', 'a second header')
        self.bad(b'p cnf 1 1\np cnf 1 1\n1 0\n', 'a second header')

    def test_clauses_spanning_and_sharing_lines(self):
        self.assertEqual(self.ok(b'p cnf 3 3\n1 2\n3 0 -1 0\n0\n'), (3, [[1, 2, 3], [-1], []]))

    def test_header_rules(self):
        self.bad(b'1 0\np cnf 1 1\n', 'before the header')
        self.bad(b'p cnf 1 1 extra\n1 0\n', "'p cnf V C'")
        self.bad(b'p dnf 1 1\n1 0\n', "'p cnf V C'")
        self.bad(b'p cnf +1 1\n1 0\n', "'p cnf V C'")
        self.bad(b'1 0\n', 'before the header')
        self.bad(b'c only\n', 'no header')
        self.bad(b'p cnf 2 2\n1 0\n', 'says 2 clauses')

    def test_tokens(self):
        for t in (b'+1', b'01', b'-0', b'1_0', b'1.0', b'x'):
            self.bad(b'p cnf 20 1\n' + t + b' 0\n', 'not a DIMACS literal')
        self.bad(b'p cnf 2 1\n3 0\n', 'exceeds')
        self.bad(b'p cnf 2 1\n1 2\n', 'ends inside a clause')

    def test_bytes(self):
        self.bad(b'p cnf 1 1\n1\x0b0\n', 'byte 0x0b')            # VT
        self.bad(b'p cnf 1 1\n1 0\x00\n', 'byte 0x00')
        self.bad(b'p cnf 1 1\n\xef\xbc\x91 0\n', 'byte 0xef')     # fullwidth digit
        self.bad(b'p cnf 1 1\n1\xa00\n', 'byte 0xa0')             # NBSP
        self.assertEqual(self.ok(b'p cnf 2 1\n1\t-2\t0\n'), (2, [[1, -2]]))

    def test_utf8_in_comments_only(self):
        self.assertEqual(self.ok('c auteur: Élodie\np cnf 1 1\n1 0\n'.encode('utf-8')), (1, [[1]]))
        self.bad('p cnf 1 1\n1 0 c Élodie\n'.encode('utf-8'), 'byte 0xc3')

    def test_satlib_trailer_is_refused(self):
        self.bad(b'p cnf 1 1\n1 0\n%\n0\n', "'%' trailer")

    def test_empty_clause_and_empty_formula(self):
        self.assertEqual(self.ok(b'p cnf 0 1\n0\n'), (0, [[]]))
        self.assertEqual(self.ok(b'p cnf 0 0\n'), (0, []))


if __name__ == '__main__':
    unittest.main(verbosity=1)
