# The Langlands Program Breaks a Symmetry Barrier in Rank Three

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25318978](https://doi.org/10.5281/zenodo.25318978)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *The Langlands Program Breaks a Symmetry Barrier in Rank Three*.

## Summary

We prove potential automorphy of every pure regular weakly compatible system of rank three over a totally real number field, over a totally real Galois extension disjoint from any prescribed finite extension, with no self-duality, ordinarity, integrality of Frobenius traces, or lower bound on gaps between distinct Hodge–Tate weights. For every regular algebraic cuspidal representation of `GL(3)` over a totally real field `F`, we also prove strong cuspidal base change after one totally real odd-degree extension `B`, simultaneously to all totally real or CM Galois extensions of `FB`, matching full local parameters including monodromy at ramified places.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/gl3_potential_automorphy_base_change_v201.pdf` | Frozen `v201` manuscript PDF (20 pages) |
| `paper/gl3_potential_automorphy_base_change.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`RankThree`, `31` unconditional `PROVED` declarations across `17` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`31` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorems A and B kept in paper):** Selected elementary algebraic, combinatorial, and number-theoretic steps of the proofs in Sections 1–8 (the centering of labels, the digit and permutation argument leaving two local types, the gap-filling shifts and label recovery, the trace and simultaneous-spectrum steps, the elliptic-curve tests, and the uniqueness of strings recovering finite-place parameters) are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
