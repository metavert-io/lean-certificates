import GraphCert.Basic
import GraphCert.Witness
import GraphCert.ColorCnf
import GraphCert.HomCnf
import GraphCert.IndepCnf
import GraphCert.Barrier

/-!
# GraphCert: certificates for invariants of explicit graphs

Exact chromatic, clique and independence numbers, homomorphism non-existence and perfect-matching (non-)existence for
graphs given by edge lists, stated with Mathlib's `SimpleGraph` definitions and checked by the kernel.

* `GraphCert.Basic`: `ofEdges n E`, transfer of invariants along isomorphisms, exact values from two bounds.
* `GraphCert.Witness`: witness tables (`colOK`, `cliqueOK`, `indepOK`, `homOK`, `pmOK`) with their soundness theorems.
* `GraphCert.ColorCnf`, `GraphCert.HomCnf`, `GraphCert.IndepCnf`: verified CNF encoders for colourings,
  homomorphisms, independent sets and cliques, with bridges from an LRAT replay (`SatGlue.checkL`) to the statements.
* `GraphCert.Barrier`: Tutte barrier certificates for graphs without a perfect matching.

Worked examples: `GraphCert.Examples.Petersen`, `GraphCert.Examples.Grotzsch`, `GraphCert.Examples.NoMatching`;
negative controls: `GraphCert.Test.Controls`.
-/
