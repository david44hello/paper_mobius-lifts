# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MobiusLifts.corollary_3_4_adjacent_gaps` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_8_unique_reduced_word` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_kmm_injective` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_tsuboi_q86` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_discriminant_not_square` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_dp_formula_31` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_elimination` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_fiber_at_one` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_figure_1_loop_swap` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_loop_orbit_separation` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_maps` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_quadratics_distinct_irreducible` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_7_scales_to_levels` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_1_circle_branches` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_2_intermediate_powers` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_3_gap_genus_and_branch_values` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_3_peak_degree` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_4_1_end_action` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_8_irrational_no_common_scale` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_continuous_lift_mem_diff` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_lift_card` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_lift_mem_rotation_iff` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_real_affine_inter_P` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_rotation_lifts_eq_translations` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.proposition_5_1_path` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_1_1_circle_amalgam` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_1_1_reduced_word_equiv` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_1_2_line_action` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_8_irrational_exp_no_poly_relation` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
