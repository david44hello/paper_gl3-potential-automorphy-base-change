# What to read

This folder proves in Lean 4 selected elementary steps of the proofs of Theorems A and B that can be stated with Lean's mathematical library (Mathlib). Theorems A and B themselves are not formalized: they require weakly compatible systems of ℓ-adic representations of number fields with p-adic Hodge conditions, automorphic representations of GL(n) over number fields, and local comparison results, which are beyond the library. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [RankThree/Paper/Statements.lean](RankThree/Paper/Statements.lean) and the shared definitions in [RankThree/Defs.lean](RankThree/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

- `sec1_2_centering` (§1.2): three distinct integer labels that are symmetric under h ↦ w − h are a − m, a, a + m with w = 2a and m > 0.
- `sec2_1_cubic_no_even_subfield` (§2.1): a field extension of degree three has no intermediate field of even degree.
- `sec3_1_prime_arithmetic` (§3.1): if 4Ntd divides p + 1, then (p − 1)/2 is odd and coprime to d, p ≡ 3 mod 4, p ≡ −1 mod N and p ≥ 4Ntd − 1.
- `sec3_2_digit_uniqueness` (§3.2): if 2m + 1 < p, two digit vectors with entries in [−m, m] whose sums Σ x_j p^j agree modulo p^f − 1 are equal.
- `sec3_3_centralizer` (§3.3): the permutations of three rows that commute with the interchange of the two extreme rows are the identity and that interchange.
- `lem_3_1_two_patterns` (Lemma 3.1, combinatorial core): rows of jumps with values in {−m, 0, m}, periodic of period f, distinguished at the first column, one of them with first jump m, whose exponents Σ h(j) p^j modulo p^f − 1 are permuted by multiplication by p and by negation, with 2m + 1 < p: either every row is constant or every row alternates, h(j) = (−1)^j h(0).
- `sec4_1_determinant` and `sec4_1_induction_sign` (§4.1): in a commutative monoid, if det^{b₀} = 1, b₀ divides d, β² = c^{n−1}, n = kd and n is even, then det^d β^{kd} = c^{n(n−1)/2} (the determinant identity of the residual mark, whose construction is not formalized); and the sign of a d-cycle times −1 is 1 for even d > 0.
- `sec4_2_shift_set` and `sec4_2_laurent_identity` (§4.2): for k ∈ {2, 3} and m, d > 0 with 2m dividing d, the shift set has d elements and is stable under s ↦ n − 1 − s (n = kd), and every integer from 0 to n − 1 is exactly once a shift plus a centered label; equivalently (Σ_A X^a)(Σ_S X^s) = 1 + X + ⋯ + X^{n−1}.
- `sec5_1_prime_to_p` (§5.1): for a prime p ≥ 3 with N − 1 < p and 0 < d < p, N ≥ 2, no divisor of 4(N − 1)d(p − 1) is divisible by p.
- `sec5_3_commutator_trace` (§5.3): for c = 2P − 1 with P = uf a rank-one projector in dimension three and h invertible, c² = 1 and the trace of c h c h⁻¹ is −1 + 4 f(hu) f(h⁻¹u).
- `sec5_3_p_element_unipotent` and `sec5_3_unipotent_power` (§5.3): a 3 × 3 matrix of p-power order in characteristic p satisfies (U − 1)³ = 0, and over any commutative ring (U − 1)³ = 0 gives U^x = 1 + x(U − 1) + binom(x, 2)(U − 1)² for every natural number x.
- `sec5_3_nonvanishing_point` and `sec5_3_exclude_traces` (§5.3): over a field of characteristic p, a nonzero polynomial of degree less than p in each variable has a nonzero value at a point with coordinates in the prime field; for nonconstant F_i and nonzero G_i of degree at most two in each variable t > 0, 4 ≠ 0 and p > 16t² times the number of coordinates, one such point makes every 4F_iG_i − 1 differ from every 1 + z + z⁻¹ with z^{4t²} = 1.
- `sec5_4_paired_markers`, `sec5_4_cyclic_difference`, `sec5_4_cyclic_kernel`, `sec5_4_distinct_entries` and `sec5_4_simple_spectrum` (§5.4): for a finite set of fibres with a fixed-point-free involution and d > 0 marker coordinates over a field of characteristic t > d with 2 ≠ 0, marker vectors exist whose paired and cyclic differences have distinct entries on every fibre; a vector indexed by ℤ/d is a cyclic difference exactly when its entries sum to zero, and the kernel is the constants; for an odd prime t > d the entries j − (d − 1)/2 in 𝔽_t are distinct, sum to zero and are negated by reversal; and, given z ≠ 0 with z^{4t²} ≠ 1 and multipliers that are distinct t-th roots of unity, the 3d products of 1, z^{2t}, z^{−2t} with the multipliers are distinct (the simple spectrum of u₀u₁, for the given input spectrum).
- `sec6_1_hasse_invariant`, `sec6_1_trace_zero` and `sec6_1_auxiliary_prime` (§6.1): for a prime q ≡ 1 mod 4 the coefficient of x^{q−1} in (x³ − x)^{(q−1)/2} is nonzero modulo q; for a prime l ≡ 3 mod 4 the sum over 𝔽_l of the quadratic character of x³ − x is zero; and for a prime q other than 2 and 7 there are arbitrarily large primes l ≡ 3 mod 4 with −l a nonsquare modulo 7 and modulo q (by Dirichlet's theorem on primes in arithmetic progressions, which is in Lean's library).
- `sec6_2_pair_sum` (§6.2): for n > 0 lines, if the jumps at the two embeddings each add up to n(n − 1)/2 and x_ℓ + y_ℓ = C on every line, then C = n − 1 and y_ℓ = n − 1 − x_ℓ.
- `sec6_3_degree_survives` (§6.3): if [E₁ : T] = d and [E₂ : T] divides a number coprime to d, then [E₁E₂ : T] = d · [E₂ : T].
- `sec7_2_cancel` and `sec7_2_label_recovery` (§7.2): for a nonempty finite set S the common factor Σ_S X^s cancels in ℤ[X, X⁻¹], so the product identity of §4.2 determines the multiset of labels, with every multiplicity.
- `sec8_2_sylow_odd_degree` (§8.2): the fixed field of a Sylow 2-subgroup of the Galois group of a finite Galois extension has odd degree.
- `sec8_3_nested` and `sec8_3_string_uniqueness` (§8.3), the uniqueness of the strings used in the paper to recover finite-place parameters: two strings whose centers lie strictly between −1/2 and 1/2 and whose starting exponents differ by an integer have nested exponent intervals, and a finite multiset of such strings is determined by its multiset of points (type, exponent).

## Not formalized

Theorems A and B; the inputs of §2 (algebraic Hecke characters, the irreducibility results used there, Lemma 2.1 on monodromy groups); the Hermitian structure of §3.1 and the Fontaine–Laffaille step of Lemma 3.1; Proposition 4.1; Proposition 5.1 and §5.2 as statements about Galois representations; Proposition 6.1 and Lemma 6.2 (Dwork families, markings, automorphy lifting, Moret-Bailly's theorem, modularity and symmetric powers); §§7.1 and 7.3 (cyclic base change and descent); §8.1 (local-global compatibility); and the reading of the §8.3 parameters at real places. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is beyond Lean's library.

## Where Lean takes another route

The Lean statements quantify over all data with the stated properties, so several are more general than the printed steps: the digit and pattern results allow any period f > 0 and either rank, the shift-set results hold for k ∈ {2, 3}, m > 0 and every d > 0 divisible by 2m, the trace formula holds over any field, and the unipotent power formula over any commutative ring. The string results take a string as a triple (bounded type, real starting exponent, number of steps). In `sec8_3_string_uniqueness` the proof recovers a longest string from its farther endpoint, instead of grouping the strings by type and by class of exponents modulo the integers as the paper does.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 31 theorems of `RankThree/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 31 theorems: only `propext`, `Classical.choice` and `Quot.sound` (two of them use only `propext` and `Quot.sound`), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats eight of them.
- The Lean kernel replayed the 14 modules containing declarations. The root module contains imports only.
- The export of the whole library (71,335 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron` (verified mode), NanoDa 0.4.19 and NanoDa 0.4.32. All seven passed. `lean4lean` and NanoDa count quotient and inductive declarations differently, so their record counts differ.
- `lake comparator` on the 31 theorems: four runs, standard and `--paranoid`, once with the NanoDa 0.4.19 bundled with the comparator and once with NanoDa 0.4.32. All four ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
