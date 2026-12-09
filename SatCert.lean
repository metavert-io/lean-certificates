import SatCert.KernelLrat
import SatCert.Encodings
import SatCert.Glue
import SatCert.GlueSeg

/-!
# SatCert: SAT certificates as Lean theorems

* `SatCert.KernelLrat`: an LRAT (RUP) proof checker that the Lean kernel can run (`decide +kernel`), with a
  soundness proof.
* `SatCert.Encodings`: CNF semantics and CNF encodings (cardinality counters, compatible families, lex-leader
  symmetry breaking, reachability, bounded walks, order encodings), each with an extension theorem; the counters,
  reachability and bounded walks also with a completeness theorem.
* `SatCert.Glue`: `SatGlue.checkL F steps = true → SatEncodings.Unsat F` for a CNF `F` built in Lean.
* `SatCert.GlueSeg`: the same for one proof split into segments (`checkSegL`, `checkFinL`), for proofs too large for one
  declaration.
-/
