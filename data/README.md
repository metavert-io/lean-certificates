# Data behind the examples

Every certificate in the Lean examples comes from files in this folder, so it can be re-checked with other tools or
regenerated. `python3 scripts/check_data.py` checks, without any solver, that each CNF is what the Python mirror of
the Lean generator writes, and that each Lean file holds exactly the packed form of the stored proof.

| Folder | Contents |
|---|---|
| `sat/` | `paley17.cnf` (`familyCNF 17 4` for the Paley graph; `paley17.cnf.fam` tags each clause with its family for `tools/sat/symcheck_cnf.py`), its trimmed LRAT proof and cake_lpr's verdict; `paley17_sym.cnf` (the same CNF with lex-leader chains appended), its trimmed proof and cake_lpr's verdict, the symmetry report `paley17_sym.json` and the orbit-split certificate `paley17_split.json` |
| `graphcert/` | for each certificate: the CNF, the trimmed LRAT proof, a JSON record (graph, value, witness, SHA-256 of the CNF and the proof, solver and checker times, cake_lpr's verdict) and the Lean file `graphcert.py certify` wrote. `GraphCert/Examples/{Petersen,Grotzsch}.lean` are assembled from these; `Chvatal` is an extra example that is not built by `lake build` (check it with `lake env lean data/graphcert/Chvatal.lean`) |
| `csp/<case>/` | `core.cnf` (the CNF of the core reasons in `reasons.json`, in order), its trimmed LRAT proof, cake_lpr's verdict and `summary.json` (sizes of the full encoding and of each core, solve times). The full encodings, up to 3 million clauses, are not stored: `tools/csp/run_case.py` regenerates them |

The trimmed proofs were produced with CaDiCaL 3.1.0 (`--lrat`) and lrat-trim 0.2.1-rc3, and each is accepted by
cake_lpr (`s VERIFIED UNSAT`; the verdicts are stored next to them). None of these tools is trusted: the Lean kernel replays every
proof against the CNF that Lean generates itself. The PSD and SOS certificates of `PSDCert.Examples` are in
`tools/sos/examples/`, next to their specifications.
