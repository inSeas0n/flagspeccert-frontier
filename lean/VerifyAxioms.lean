import FlagSpecCert

/-!
# VerifyAxioms — Exhaustive Constructive Axiom Audit

Audits every core public theorem across all 7 Pure-`Init` Lean `4.37.0` modules of
`FlagSpecCert v1.0.0`. Every audited theorem MUST depend ONLY on a subset of
`{propext, Quot.sound}` — ZERO `Classical.choice`, `sorryAx`, `native_decide`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, `bv_decide`, or `grind`.
-/

-- RatQ core soundness
#print axioms FlagSpecCert.RatQ.sq_nonneg
#print axioms FlagSpecCert.RatQ.reduce_equiv
#print axioms FlagSpecCert.RatQ.reduce_den_le
#print axioms FlagSpecCert.RatQ.sumFin_nonneg
#print axioms FlagSpecCert.RatQ.ldlt_quad_eq_weighted_sq
#print axioms FlagSpecCert.RatQ.ldlt_quad_nonneg
#print axioms FlagSpecCert.RatQ.psd_of_ldlt_equiv
#print axioms FlagSpecCert.RatQ.verifyLdlt_sound
#print axioms FlagSpecCert.RatQ.frobInner_ldlt_eq_weighted_quad
#print axioms FlagSpecCert.RatQ.frobInner_ldlt_nonneg
#print axioms FlagSpecCert.RatQ.frobInner_psd_nonneg
#print axioms FlagSpecCert.RatQ.verifyLdltFast_sound

-- Pillar 1: FlagAlgebra (FS1a / FS1b + BUG1a / BUG1b)
#print axioms FlagSpecCert.FlagAlgebra.mantel_cs_unlabel_formula
#print axioms FlagSpecCert.FlagAlgebra.mantel_chain_rule_identity
#print axioms FlagSpecCert.FlagAlgebra.mantel_cs_psd_bound
#print axioms FlagSpecCert.FlagAlgebra.mantel_turan_sharpness
#print axioms FlagSpecCert.FlagAlgebra.sumNat_cauchy_schwarz
#print axioms FlagSpecCert.FlagAlgebra.mantel_finite_graph_bound
#print axioms FlagSpecCert.FlagAlgebra.flag_block_cs_nonneg
#print axioms FlagSpecCert.FlagAlgebra.flag_psd_two_block_sound
#print axioms FlagSpecCert.FlagAlgebra.flag_psd_three_block_sound
#print axioms FlagSpecCert.FlagAlgebra.k4_free_turan_cert_valid
#print axioms FlagSpecCert.FlagAlgebra.k4_free_turan_bound
#print axioms FlagSpecCert.FlagAlgebra.erdos_pentagon_cert_valid
#print axioms FlagSpecCert.FlagAlgebra.erdos_pentagon_bound
#print axioms FlagSpecCert.FlagAlgebra.erdos_pentagon_c5_blowup_tight
#print axioms FlagSpecCert.FlagAlgebra.bug1a_broken_norm_refuted
#print axioms FlagSpecCert.FlagAlgebra.bug1b_neg_pivot_refuted

-- Pillar 2: LocalFlag (FS2a / FS2b + BUG2a / BUG2b)
#print axioms FlagSpecCert.LocalFlag.isTriangleFreeBool_sound
#print axioms FlagSpecCert.LocalFlag.clebsch_irrefl
#print axioms FlagSpecCert.LocalFlag.clebsch_symm
#print axioms FlagSpecCert.LocalFlag.clebsch_five_regular
#print axioms FlagSpecCert.LocalFlag.clebsch_twice_edges
#print axioms FlagSpecCert.LocalFlag.clebsch_triangle_free
#print axioms FlagSpecCert.LocalFlag.mem_clebschNeighbors_iff
#print axioms FlagSpecCert.LocalFlag.clebsch_rooted_pentagons_eq_60
#print axioms FlagSpecCert.LocalFlag.clebsch_pentagon_count_eq_192
#print axioms FlagSpecCert.LocalFlag.blowup_pentagon_injective_classes
#print axioms FlagSpecCert.LocalFlag.clebsch_blowup_ratio_invariant
#print axioms FlagSpecCert.LocalFlag.clebsch_le_local_flag_bounds
#print axioms FlagSpecCert.LocalFlag.local_flag_density_implies_global_bound
#print axioms FlagSpecCert.LocalFlag.local_flag_simple_bound_40
#print axioms FlagSpecCert.LocalFlag.local_flag_tight_bound_2073
#print axioms FlagSpecCert.LocalFlag.clebsch_satisfies_local_flag_bounds
#print axioms FlagSpecCert.LocalFlag.bug2a_false_bound_1_60_refuted
#print axioms FlagSpecCert.LocalFlag.bug2b_triangle_hypothesis_essential

-- Pillar 3: LovaszTheta (FS3a / FS3b + BUG3a / BUG3b)
#print axioms FlagSpecCert.LovaszTheta.verifyDualLovaszMatrix_sound
#print axioms FlagSpecCert.LovaszTheta.sumFin_ofNat_indep
#print axioms FlagSpecCert.LovaszTheta.quadForm_sub
#print axioms FlagSpecCert.LovaszTheta.quadForm_scalIdent_indep
#print axioms FlagSpecCert.LovaszTheta.quadForm_dualLovasz_indep
#print axioms FlagSpecCert.LovaszTheta.dual_lovasz_certifies_indep_set
#print axioms FlagSpecCert.LovaszTheta.dual_lovasz_certifies_nat_floor
#print axioms FlagSpecCert.LovaszTheta.lovasz_weak_duality
#print axioms FlagSpecCert.LovaszTheta.c5_lovasz_dual_cert_valid
#print axioms FlagSpecCert.LovaszTheta.alpha_c5_le_two
#print axioms FlagSpecCert.LovaszTheta.c5_indep_witness_tight
#print axioms FlagSpecCert.LovaszTheta.bug3a_dropped_nonedge_refuted
#print axioms FlagSpecCert.LovaszTheta.bug3b_neg_pivot_and_asym_refuted

-- Pillar 4: RamanujanLift (FS4a / FS4b + BUG4a / BUG4b)
#print axioms FlagSpecCert.RamanujanLift.h2_block_diag_2lift
#print axioms FlagSpecCert.RamanujanLift.quadForm_matSq_symm
#print axioms FlagSpecCert.RamanujanLift.quadForm_scalIdent_vec
#print axioms FlagSpecCert.RamanujanLift.ramanujan_psd_cert_bound
#print axioms FlagSpecCert.RamanujanLift.ramanujan_eigenvalue_sq_bound
#print axioms FlagSpecCert.RamanujanLift.switching_gauge_preserves_sq_spectrum
#print axioms FlagSpecCert.RamanujanLift.k4_one_edge_lift_ramanujan
#print axioms FlagSpecCert.RamanujanLift.k4_two_edge_gauge_trap_refuted
#print axioms FlagSpecCert.RamanujanLift.garland_trickle_down_bound
#print axioms FlagSpecCert.RamanujanLift.octahedron_colorable_2d_witness
#print axioms FlagSpecCert.RamanujanLift.bug4a_trivial_lift_refuted
#print axioms FlagSpecCert.RamanujanLift.bug4b_garland_threshold_violation_refuted

-- Pillar 5: CheegerTau (FS5a / FS5b + Compositional Gate + BUG5a / BUG5b)
#print axioms FlagSpecCert.CheegerTau.absDiffFromOne_ge_both
#print axioms FlagSpecCert.CheegerTau.absDiffFromOne_le_iff
#print axioms FlagSpecCert.CheegerTau.laplacian_trace_forces_ln_gt_one
#print axioms FlagSpecCert.CheegerTau.tau_eq_max_endpoints
#print axioms FlagSpecCert.CheegerTau.bipartite_tau_eq_one
#print axioms FlagSpecCert.CheegerTau.spectral_gap_strict_iff_tau_lt_one
#print axioms FlagSpecCert.CheegerTau.cut_test_vec_orthogonal
#print axioms FlagSpecCert.CheegerTau.cut_test_vec_norm_sq
#print axioms FlagSpecCert.CheegerTau.cut_walk_norm_sq_identity
#print axioms FlagSpecCert.CheegerTau.cut_rayleigh_lower_bound
#print axioms FlagSpecCert.CheegerTau.c4_cut_rayleigh_sharp
#print axioms FlagSpecCert.CheegerTau.verifyCheegerCutBound_sound
#print axioms FlagSpecCert.CheegerTau.verifyFlagSpecPipeline_sound
#print axioms FlagSpecCert.CheegerTau.flagspec_pipeline_inhabited
#print axioms FlagSpecCert.CheegerTau.bug5a_bipartite_naive_gap_refuted
#print axioms FlagSpecCert.CheegerTau.bug5b_dropped_orthog_term_refuted

-- GoldenVectors & Non-Vacuity
#print axioms FlagSpecCert.GoldenVectors.golden_vector_count_ge_40
#print axioms FlagSpecCert.GoldenVectors.golden_vector_count_eq_46
#print axioms FlagSpecCert.GoldenVectors.golden_vectors_cover_all_pillars
#print axioms FlagSpecCert.GoldenVectors.all_five_pillars_inhabited
