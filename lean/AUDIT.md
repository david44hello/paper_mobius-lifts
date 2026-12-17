# Kernel axiom audit

Lean reported dependencies for 41 distinct declarations in 41 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MobiusLifts.corollary_3_4_adjacent_gaps` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_3_4_gap_strict_gt_endpoint` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_8_unique_reduced_word_of_circle` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_kmm_injective` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_kmm_injective_of_circle` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_tsuboi_q86` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.corollary_tsuboi_q86_of_circle` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_discriminant_not_square` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_dp_formula_31` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_elimination` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_fiber_at_one` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_figure_1_loop_swap` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_loop_orbit_separation` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_maps` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_2_1_quadratics_distinct_irreducible` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.example_7_scales_to_levels` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_1_circle_branches` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_2_intermediate_powers` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_3_gap_genus_and_branch_values` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_3_3_peak_degree` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.lemma_4_1_end_action` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_5_1_conj_rot_is_connector` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_5_2_finite_subgroup_fixed_point` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_5_2_two_rotations_infinite` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_5_4_one_gap_example` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_5_5_displacement_cosine` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_5_5_fold_palindromic_and_lex_growth` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_6_shortest_arc_bounds` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_8_irrational_no_common_scale` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_continuous_lift_mem_diff` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_diskAut_commutes_reflect` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_lift_card` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_lift_mem_rotation_iff` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_real_affine_inter_P` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.prop_rotation_lifts_eq_translations` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.proposition_5_1_path` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_1_1_circle_amalgam` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_1_1_reduced_word_equiv` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_1_2_line_action` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_1_2_line_action_of_circle` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MobiusLifts.theorem_8_irrational_exp_no_poly_relation` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
