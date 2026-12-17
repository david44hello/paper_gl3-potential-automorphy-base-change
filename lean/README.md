# Lean proofs: steps of potential automorphy in rank three and Galois base change for GL(3)

This folder proves in Lean 4 selected elementary steps of the proofs of the paper's two theorems, stated with Lean's mathematical library: the centering of the labels, the digit and permutation argument that leaves two local types, the gap-filling shifts and the recovery of each label, the trace, unipotence and prime-field steps behind the simultaneous spectrum, the separation of the markers, the elliptic-curve and auxiliary-prime tests, the paired jumps, the degree and odd-degree steps, and the uniqueness of the strings used to recover finite-place parameters. Every theorem is proved outright, with its hypotheses stated in full. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 31 distinct declarations across 19 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
