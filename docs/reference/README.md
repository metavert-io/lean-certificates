# API reference

One page per library, organised by module: what each module provides, its main definitions and theorems with a
line each, and how they fit together. Theorems in **bold** are the ones most users call. The full statements are in
the Lean files, where every library declaration listed here has a docstring (in an editor, hover over a name to read
it).

| Page | Modules |
|---|---|
| [SatCert](SatCert.md) | `SatCert.KernelLrat`, `SatCert.Encodings`, `SatCert.Glue`, `SatCert.GlueSeg`, `SatCert.Examples.*` |
| [CertCheck](CertCheck.md) | `CertCheck.Basic`, `CertCheck.Examples` |
| [GraphCert](GraphCert.md) | `GraphCert.Basic`, `GraphCert.Witness`, `GraphCert.ColorCnf`, `GraphCert.HomCnf`, `GraphCert.IndepCnf`, `GraphCert.Barrier`, `GraphCert.Examples.*`, `GraphCert.Test.Controls` |
| [CspPoly](CspPoly.md) | `CspPoly.Basic`, `CspPoly.Examples.*` |
| [PSDCert](PSDCert.md) | `PSDCert.Basic`, `PSDCert.Examples.*` |
| [Tools](tools.md) | the Python side: `tools/sat`, `tools/graphcert`, `tools/csp`, `tools/sos` |

How the libraries depend on each other:

```
SatCert.KernelLrat ──┐
SatCert.Encodings ───┴─► SatCert.Glue ─► SatCert.GlueSeg
                              │
                              ├─► GraphCert.ColorCnf, HomCnf, IndepCnf, Barrier  (with GraphCert.Basic, Witness)
                              └─► CspPoly.Basic
CertCheck.Basic, PSDCert.Basic: Mathlib only
```

Each library has a root module of the same name (`import GraphCert`) that imports its core modules but not its
examples; import an example by its full name (`import GraphCert.Examples.Petersen`).

To look a declaration up from Lean, `#check @GraphCert.chromaticNumber_eq_of_checkL` prints its full statement and
`#print axioms` its axioms (see the [usage guide](../usage.md)).
