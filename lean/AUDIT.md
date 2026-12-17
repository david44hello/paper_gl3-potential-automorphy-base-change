# Kernel axiom audit

Lean reported dependencies for 31 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RankThree.lem_3_1_two_patterns` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec1_2_centering` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec2_1_cubic_no_even_subfield` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec3_1_prime_arithmetic` | 8 | `Quot.sound`, `propext` |
| `RankThree.sec3_2_digit_uniqueness` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec3_3_centralizer` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec4_1_determinant` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec4_1_induction_sign` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec4_2_laurent_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec4_2_shift_set` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_1_prime_to_p` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_3_commutator_trace` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_3_exclude_traces` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_3_nonvanishing_point` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_3_p_element_unipotent` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_3_unipotent_power` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_4_cyclic_difference` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_4_cyclic_kernel` | 21 | `Quot.sound`, `propext` |
| `RankThree.sec5_4_distinct_entries` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_4_paired_markers` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec5_4_simple_spectrum` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec6_1_auxiliary_prime` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec6_1_hasse_invariant` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec6_1_trace_zero` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec6_2_pair_sum` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec6_3_degree_survives` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec7_2_cancel` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec7_2_label_recovery` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec8_2_sylow_odd_degree` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec8_3_nested` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `RankThree.sec8_3_string_uniqueness` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
