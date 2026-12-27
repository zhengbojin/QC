/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Basic
import QC.Circuit
import QC.CBTM
import QC.Elem
import QC.Magic
import QC.Fourier
import QC.Characters
import QC.QFT4
import QC.QFT
import QC.ShorAssembly
import QC.QFTPeak
import QC.ShorOrder2
import QC.ShorBridge
import QC.QFTPeakGeneral
import QC.ShorWindow
import QC.ShorWindowGeneral
import QC.AbelianFourier
import QC.CircuitEnd
import QC.AmpBridge
import QC.AmpGeneral
import QC.AmpConstant
import QC.BitParam
import QC.BitKappa
import QC.RootGenerators
import QC.RTrigger
import QC.RTwoIso
import QC.RTriggerAtLeast
import QC.PTime
import QC.ShorSeparate
import QC.ShorEnd
import QC.BQPClass
import QC.KappaMeta
import QC.UniformInterface
import QC.PaddingBridge
import QC.QFTGates
import QC.QFTRecursion
import QC.QFTDecoder
import QC.QFTCompile
import QC.QFTUniformBits
import QC.SwapDecomp
import QC.InputMarked
import QC.BQPAtmFixed
import QC.BPPAtm
import QC.BQPAtm
import QC.BQPAtmAnc
import QC.BQPAtmAncCompile
import QC.BQPAtmGen
import QC.ParitySep
import QC.BQPAtmUniform
import QC.ShorBQP
import QC.ToffoliDecomp
import QC.BPPBQP
import QC.BPPRand
import QC.BQPAtmSep
import QC.BQPAtmSepConst
import QC.TokenChoice
import QC.AlphaBridge
import QC.BlankAlpha
import QC.FactorArith
import QC.PrimeAtom
import QC.SelectionNondet
import QC.CanonicalSelection
import QC.PTrivial
import QC.SingleParam
import QC.RestrictedNext
import QC.FactorKappaOne
import QC.LocPEquality
import QC.AlphaAlgebra
import QC.NondetSelection
import QC.Separation
import QC.BQPDegeneracy
import QC.KappaDimension
import QC.InputFormat
import QC.HashChoice
import QC.FactorWitness
import QC.BQPRepair
import QC.ShorHalf
import QC.ShorCombine
import QC.ShorCircuit
import QC.KappaStructure
import QC.FoldMetric
import QC.ShorMinimal
import QC.ShorKappa
import QC.KappaEncoding
import QC.KappaRelative
import QC.CBTMPoly
import QC.PCharacterization
import QC.KappaUnify
import QC.KappaCompose
import QC.Decision
import QC.LocalMachine
import QC.FiniteTM
import QC.PEquality
import QC.SqrtTwo
import QC.Padding
import QC.QuantumMechanics
import QC.Clifford
import QC.Tensor
import QC.Grover
import QC.Kappa

/-!
# QC-Lean：总索引与公理审计

本文件是工程的入口（`lake build` 的默认目标），并在构建时打印全部核心定理的公理依赖，
用于确认：**没有任何 `sorry`，且只依赖 Lean 的三条标准公理**
（`propext`、`Classical.choice`、`Quot.sound`）。
-/

set_option autoImplicit false

namespace QC
namespace Audit

/-! ## 第 2 章：ACC₀-CBTM 的虚部代数 -/

#print axioms Machine.noImag_step
#print axioms Machine.noImag_reach
#print axioms Machine.deterministic_of_classical
#print axioms Machine.no_branch_of_classical
#print axioms Machine.branch_implies_mark

/-! ## 第 3 章：相位域 ℚ(i, √2) 与虚部自同构 -/

#print axioms Elem.ii_mul_ii
#print axioms Elem.rr_mul_rr
#print axioms Elem.flipI_mul
#print axioms Elem.flipR_mul
#print axioms Elem.flipI_involutive
#print axioms Elem.flipR_involutive
#print axioms Elem.flipI_flipR_comm

/-! ## 轴 B：T 门框架与 Bravyi–Gosset 模拟的有限核心 -/

#print axioms Gates.X_sq
#print axioms Gates.Z_sq
#print axioms Gates.Y_sq
#print axioms Gates.S_mul_S_eq_Z
#print axioms Gates.S_pow_four_eq_I
#print axioms Gates.H_mul_H_eq_I
#print axioms Gates.alpha_add_beta
#print axioms Gates.alpha_sub_beta
#print axioms Gates.T_frame
#print axioms Gates.branchCount_eq_pow

/-! ## 轴 A 实例之二：ℤ/4 的 QFT 字符正交（ℚ(i) 上） -/

#print axioms QFT4.chi1_sum_zero
#print axioms QFT4.chi2_sum_zero
#print axioms QFT4.chi3_sum_zero
#print axioms QFT4.chi0_sum_four

/-! ## 小型 ring 内核（基础有理算术） -/

#print axioms RatKernel.half_add_half
#print axioms RatKernel.quarter_add_quarter
#print axioms RatKernel.quarter_add_neg_quarter
#print axioms RatKernel.two_add_two

/-! ## 轴 A：字符正交与几何和（QFT 折叠的代数核心） -/

#print axioms FieldLike.geomSum_telescope
#print axioms FieldLike.geomSum_zero_of_pow_ne_one
#print axioms FieldLike.geomSum_one_eq_natSum
#print axioms geomSum_neg_one_two

/-! ## 轴 A 之二：有限循环群的字符表与对偶群 -/

#print axioms FieldLike.pow_mod_eq_pow
#print axioms chi_mul
#print axioms chi_mul_conj_eq_one
#print axioms charSum_eq_zero_of_ne
#print axioms charSum_eq_natSum


/-! ## 量子层（Mathlib）：机制、Clifford、电路、κ -/

#print axioms Quantum.normSq_plus
#print axioms Quantum.H_ket0
#print axioms Quantum.X_unitary
#print axioms Quantum.S_unitary
#print axioms Quantum.H_unitary
#print axioms Quantum.T_unitary
#print axioms Quantum.ip_mulVec
#print axioms Quantum.normSq_preserved
#print axioms Quantum.prob_sum
#print axioms Quantum.volume_sample_zero
#print axioms Quantum.X_clifford
#print axioms Quantum.S_clifford
#print axioms Quantum.H_clifford
#print axioms Quantum.T_not_clifford
#print axioms Quantum.run_preserves_normalized
#print axioms Quantum.bqp_mech_char
#print axioms Quantum.cliffordCircuit_pauli
#print axioms Quantum.tensor_normSq
#print axioms Quantum.tensor_normalized
#print axioms Quantum.bell_normalized
#print axioms Quantum.bell_not_product

/-! ## Grover 振幅放大 -/

#print axioms Grover.refl_orthogonal
#print axioms Grover.refl_involution
#print axioms Grover.oracle_reflection
#print axioms Grover.grover_step_rotation
#print axioms Grover.grover_half
#print axioms Quantum.kappa_quantum
#print axioms Quantum.one_choice_covers
#print axioms Quantum.kappa_one_exponential_space

/-! ## 编码不变性（padding） -/

#print axioms Padding.pad_im_false
#print axioms Padding.pad_inj
#print axioms Padding.padImg_inj
#print axioms Padding.padClass_subset_iff
#print axioms Padding.padClass_eq_iff
#print axioms Padding.padClass_sep_iff

end Audit
end QC

/-! ## 新增模块审计（v0.49 补齐；此前脚本插入未生效） -/

namespace QC
namespace KappaDim
#print axioms finrank_adjoin_mul
#print axioms finrank_adjoin_of_minpoly
#print axioms finrank_adjoin_prime_root
#print axioms finrank_quadratic
#print axioms roots_of_unity_dependent
#print axioms sqrt_prime_linear_independent
#print axioms sqrt_two_independent
#print axioms finrank_adjoin_quadratic
#print axioms n_generators_degree
#print axioms n_generators_degree_range
#print axioms sqrt_prime_not_mem_adjoin_sqrt_prime
#print axioms two_generators_degree
#print axioms kappaDim_le_iff
#print axioms kappaDim_eq_zero_iff
#print axioms kappaDim_eq_one_iff
#print axioms kappaDim_ge_iff
#print axioms n_generators_kappa_ge_n
#print axioms kappa_zero_P
#print axioms one_generator_kappa_one
#print axioms one_generator_kappa_one_binary
#print axioms shor_one_generator
#print axioms shor_dimension_dual
#print axioms shor_dimension_r
#print axioms npc_dimension
#print axioms kappa_dimension_table
#print axioms boundary_kappa_counts_steps_not_width
#print axioms boundary_arity_invariance
#print axioms boundary_PTrivial_degenerate
#print axioms boundary_locTM_min_kappa_is_P_question
#print axioms boundary_factoring_search_not_FP
end KappaDim
end QC

namespace QC
namespace Separation
#print axioms wordToNat_eq_sum
#print axioms P_eq_BQP_iff_set_eq
#print axioms wordToNat_eq_of_start_eq
#print axioms inBQP_any
#print axioms SearchFP_mono
#print axioms SearchFP_eq_of_unique
#print axioms SearchFP_unique
#print axioms searchBQP_any
#print axioms searchBQPWith_iff
#print axioms binarySearch_spec
#print axioms binarySearch_le_bound
#print axioms binarySearchReduction_nonvacuous
#print axioms binary_search_of_decider
#print axioms binary_search_reduces
#print axioms P_eq_BQP_imp_search_in_FP
#print axioms search_not_FP_imp_P_ne_BQP
#print axioms search_not_FP_all_imp_P_ne_BQP
#print axioms factoring_search_not_FP_imp_P_ne_BQP
#print axioms composite_in_P_aks
#print axioms compositeLang_ne_binaryLang_factorSearch
#print axioms composite_in_P
#print axioms composite_cannot_separate
#print axioms aksInterface_framework
#print axioms framework_separation
#print axioms p_F_lt_bqp_citation
#print axioms framework_p_F_ne_bqp_F
#print axioms encoding_relativity_citation
#print axioms markerLang_in_P_0_citation
#print axioms aks_verifies_only_citation
#print axioms aksSelection_decides_primes_citation
#print axioms shor_end_to_end_citation
#print axioms not_P_eq_BQP
#print axioms SearchFP_isPolynomial_of_bounded
#print axioms searchFP_factorSearch_isPolynomial
#print axioms binaryLang_inP_framework
#print axioms framework_degeneracy
end Separation
end QC

namespace QC
namespace NondetSel
#print axioms nondet_sel_not_functional
#print axioms nondet_sel_not_functional_at
#print axioms no_det_equals_nondet
#print axioms graph_eq_nondet_iff
#print axioms nondet_sel_ge_two
#print axioms canonicalSolver
#print axioms canonicalSolver_mem
#print axioms canonical_det_solver
#print axioms canonical_det_solver_spf
#print axioms canonical_det_solver_spf_mem
#print axioms canonical_selector_prime_and_dvd
#print axioms canonical_min_unique_selectionSet
#print axioms canonical_solver_is_function
#print axioms graph_subset_nondet
#print axioms graph_subset_nondet_relation
#print axioms graph_proper_subset_nondet
#print axioms nondet_vs_det_gap
#print axioms nondet_and_det_compatible
#print axioms multivalued_does_not_imply_no_det_solver
#print axioms card_two_does_not_imply_arbitrary
#print axioms semiprime_two_elements
#print axioms semiprime_selectionSet_eq
#print axioms semiprime_selectionSet_eq_pair
#print axioms semiprime_selectionSet_two
#print axioms semiprime_selectionSet_ncard_two
#print axioms semiprime_pair_unique
#print axioms semiprime_selectionSet_pair_unique
#print axioms semiprime_two_elements_and_canonical_min
#print axioms provable_statement
#print axioms unprovable_statement_doc
#print axioms selection_point_not_functional
#print axioms canonical_solver_yields_factor
#print axioms selection_dichotomy_nondet
#print axioms selection_dichotomy_nondet_right
#print axioms canonical_selection_functional_ref
#print axioms selection_witness_necessary_ref
#print axioms kappa_zero_no_selection_ref
#print axioms card_two_and_det_solver_coexist
#print axioms no_P_ne_BQP_from_card_two
end NondetSel
end QC

namespace QC
namespace AlphaAlgebra
#print axioms minpoly_eq'
#print axioms alpha_not_rational
#print axioms alpha_not_rational'
#print axioms alpha_not_rational_exists
#print axioms alpha_sq_not_rational
#print axioms exists_complex_root
#print axioms ofReal_rpow_pow
#print axioms exists_irrational_root
#print axioms exists_real_irrational_root
#print axioms ofReal_sqrt_prime_sq
#print axioms sqrt_prime_not_rational
#print axioms symEmbed
#print axioms symEmbed_classical
#print axioms symEmbed_token
#print axioms symEmbed_eq_re_add_coeff
#print axioms alphaCoeff
#print axioms alphaCoeff_zero_or_one
#print axioms alphaCoeff_eq_zero_iff
#print axioms alphaCoeff_eq_one_iff
#print axioms symEmbed_mem_range_of_classical
#print axioms symEmbed_range_classical
#print axioms symEmbed_injective
#print axioms symEmbed_injective_of_pow
#print axioms symEmbed_eq_iff
#print axioms symEmbed_mem_range_iff
#print axioms symEmbed_not_mem_range_iff
#print axioms symEmbed_range_eq
#print axioms symEmbed_eq_re_iff_classical
#print axioms deterministic_stays_rational
#print axioms deterministic_image_in_Q
#print axioms deterministic_from_decision_start_in_Q
#print axioms deterministic_from_term_start_in_Q
#print axioms kappaZero_read_classical
#print axioms token_requires_input_general
#print axioms token_requires_input
#print axioms algebraic_reading_matches_token
#print axioms blindness_citation
#print axioms blindness_set_citation
#print axioms conjugate_pow
#print axioms conjugates_not_rational
#print axioms conjugates_distinct
#print axioms r_arity_conjugate_blindness
#print axioms r_arity_kappa_one
#print axioms model_degeneracy_citations
end AlphaAlgebra
end QC

namespace QC
namespace InputFormat
#print axioms toF4_ofF4
#print axioms ofF4_toF4
#print axioms toF4_injective
#print axioms toF4_surjective
#print axioms c4EquivF4
#print axioms im_toF4_zero
#print axioms im_toF4_one
#print axioms im_toF4_tri
#print axioms im_toF4_hash
#print axioms tri_is_alpha
#print axioms hash_is_beta
#print axioms bitsOfNat_injective
#print axioms encodeC4_injective
#print axioms factorInput_injective
#print axioms factorInput_token_at_end
#print axioms factorInput_mem_im_true_iff
#print axioms hash_forces_branch
#print axioms tri_forces_branch
#print axioms hash_card_two_iff
#print axioms tri_card_two_iff
#print axioms hash_two_results
#print axioms tri_two_results
#print axioms toCBTM_hash_forces_branch
#print axioms toCBTM_tri_forces_branch
#print axioms hash_not_classical
#print axioms p_cannot_read_hash
#print axioms p_cannot_read_tri
#print axioms restricted_transition_hash_empty
#print axioms p_cannot_read_hash_no_branch
#print axioms restricted_no_accepts_hash
#print axioms appendToken_eq_encodeC4
#print axioms appendToken_prefix_encodeC4
#print axioms appendToken_token_iff_format
#print axioms selection_iff_multiple_citation
#print axioms hash_branch_is_selection
#print axioms witness_trivial_on_format
#print axioms witness_trivial_on_format_aligned_iff
#print axioms witness_trivial_on_format_of_aligned
#print axioms factorInput_one_not_aligned
#print axioms witness_not_aligned_one
#print axioms formatTokenLang_eq_image
#print axioms token_witness_only_depends_on_hash
#print axioms no_separation_from_format_alone
#print axioms bqp_needs_probability
#print axioms p_ne_bqp_reduction_citation
end InputFormat
end QC

namespace QC
namespace HashChoice
#print axioms hash_branches
#print axioms hash_branches_iff
#print axioms hash_branches_restricted
#print axioms hash_branches_not_unconditional
#print axioms hash_is_branch_point
#print axioms hash_is_branch_point_qc
#print axioms hash_r_ary
#print axioms hash_r_ary_oneR
#print axioms wide_branch_kappa_one
#print axioms wide_branch_kappa_one_pow2
#print axioms wide_branch_pow2_successors
#print axioms factorBranch_end_wide_branch
#print axioms prime_selection_wide_branch
#print axioms prime_selection_one_branch
#print axioms prime_candidate_selection
#print axioms shor_one_choice
#print axioms shor_one_choice_global
#print axioms shor_choice_space
#print axioms shor_vs_branch_structure
#print axioms hash_choice_exists_semantics
#print axioms shor_end_to_end_probabilistic
#print axioms shor_probabilistic_semantics
#print axioms both_kappa_one_but_differ
#print axioms hash_not_shor
#print axioms kappa_one_not_separation
end HashChoice
end QC

namespace QC
namespace FactorWitness
#print axioms factorLe_eq_binaryLang
#print axioms factorLe_iff
#print axioms factorLe_iff_exists
#print axioms factorLe_pairWord
#print axioms factorLe_prefix_mono
#print axioms factorLe_mono
#print axioms factorLe_iff_search_iff
#print axioms factorSearch_exists_iff_composite
#print axioms factorSearch_iff_hasNontrivialFactor_citation
#print axioms factorLe_pairWord_self_iff_composite
#print axioms not_factorLe_pairWord_six_one
#print axioms composite_six
#print axioms compositeLang_six
#print axioms factorLe_in_P_imp_search_FP
#print axioms factorSearchReduction
#print axioms searchFP_of_factorSearchReduction
#print axioms factorLe_in_P_iff_search_FP_of_bridge
#print axioms searchToThresholdP_framework
#print axioms factorLe_in_P_iff_search_FP
#print axioms searchBQPWith_factorSearch_iff
#print axioms search_not_FP_imp_factorLe_not_P
#print axioms factoring_witness_separation
#print axioms factoring_witness_separation_canonical
#print axioms factoring_witness_separation_applied
#print axioms factoring_witness_separation_canonical_applied
#print axioms factoring_witness_separation_of_open
#print axioms not_searchFP_imp_not_factorSearchReduction
#print axioms factorLe_in_BQP_trivial
#print axioms factorLe_in_BQP_of_bridge
#print axioms searchToThresholdBQP_of_reduction
#print axioms factorLe_in_BQP_of_shor
#print axioms factorLe_in_BQP_conditional
#print axioms factorLe_in_BQP_conditionalReduction
#print axioms shor_end_to_end_gives_factorSearch
#print axioms shor_mass_ge_phi_over_r_citation
#print axioms shor_kappa_eq_one_citation
#print axioms shor_kappa_one_machine
#print axioms shor_successProb_citation
#print axioms shor_searchBQP_citation
#print axioms factoring_iff_selection_citation
#print axioms factorSearch_spf
#print axioms spf_min_citation
#print axioms composite_not_witness
#print axioms composite_not_witness_aks
#print axioms composite_not_witness_unconditional
#print axioms compositeLang_ne_factorLe
#print axioms composite_in_P_citation
#print axioms aksInterface_framework_citation
#print axioms framework_not_P_eq_BQP
#print axioms factorLe_in_P_framework
#print axioms inBQP_any_citation
#print axioms searchFP_factorSearch_top_citation
#print axioms searchFP_factorSearch_isPolynomial_citation
#print axioms restricted_machine_cannot_read_hash
#print axioms factorInput_ends_with_hash
#print axioms hash_token_not_classical
#print axioms structural_witness_summary
#print axioms framework_witness_not_classical
#print axioms no_separation_from_format_alone_citation
#print axioms framework_degeneracy_summary
end FactorWitness
end QC

namespace QC
namespace BQPRepair
#print axioms check_arbitrary_is_top
#print axioms reason_list
#print axioms bqp_aligned_top_citation
#print axioms bqp_F_aligned_eq_univ_citation
#print axioms framework_p_lt_top_citation
#print axioms framework_p_ne_top_citation
#print axioms degeneracy_pack
#print axioms ampTotalMass_eq_one
#print axioms ampTotalMass_ge_two_thirds
#print axioms ampTotalSpec_true
#print axioms exist_is_not_prob
#print axioms amp_generalizes_prob
#print axioms shorAmpFun_normalized
#print axioms shor_amp_mass_eq
#print axioms shor_amp_ge_phi
#print axioms amplification_to_two_thirds
#print axioms amplification_to_two_thirds_explicit
#print axioms shor_amp_amplified
#print axioms shor_end_to_end_citation
#print axioms shor_kappa_eq_one_citation
#print axioms shor_prob_div_cast_ge_citation
#print axioms shor_is_amp
#print axioms shor_amp_accept_spec_of_mass_ge
#print axioms factor_le_in_amp_class
#print axioms factor_le_in_bqpModel
#print axioms inAmpClass_to_bqpModel
#print axioms bornAccept_uniformSingleton
#print axioms uniformSingletonModel_decides
#print axioms bornAccept_uniformWordSingleton
#print axioms uniformWordSingletonModel_decides
#print axioms inBQPModel_nonempty
#print axioms bornAccept_shorSingleton
#print axioms shorSingletonModel_decides
#print axioms P_localFin_iff_InP_Classical
#print axioms P_localFin_finite_machine
#print axioms P_localFin_singleton_nil
#print axioms P_ne_BQP_of_factorLe
#print axioms factoring_separation_skeleton_citation
#print axioms honest_boundaries
end BQPRepair
end QC

namespace QC
namespace BQPDegeneracy
#print axioms bqp_aligned_top
#print axioms bqp_F_aligned_eq_univ
#print axioms p_F_lt_top
#print axioms p_F_ne_top
#print axioms bqp_F_degenerate_summary
end BQPDegeneracy
end QC

namespace QC
namespace QFTRec
#print axioms QC.QFTRec.bitRevAux_involutive
#print axioms QC.QFTRec.bitRevAux_injective_on
#print axioms QC.QFTRec.revMatNext_mul_apply
#print axioms QC.QFTRec.stepProduct_apply
#print axioms QC.QFTRec.qft_entry_algebra
#print axioms QC.QFTRec.stepProduct_rotRight
#print axioms QC.QFTRec.stepProduct_std_rev
#print axioms QC.QFTRec.qftRecursion_rot_all
#print axioms QC.QFTRec.qftRecursion_std_all
#print axioms QC.QFTRec.qftRecursion_false_of_two_le
#print axioms QC.QFTRec.qftRecursion_two_false
#print axioms QC.QFTRec.qftRecursion_iff_le_one
#print axioms QC.QFTRec.qftRecRun_eq_qftMatrix
#print axioms QC.QFTRec.isQFTRecursive_iff
#print axioms QC.QFTRec.not_QFTUniformityObligation_zero
end QFTRec
end QC

namespace QC
namespace QFTCompile
#print axioms QC.QFTCompile.evalList_compileU
#print axioms QC.QFTCompile.eval_compile
#print axioms QC.QFTCompile.eval_compileQFT
#print axioms QC.QFTCompile.eval_compile_eq_qftRecRun
#print axioms QC.QFTCompile.compile_length_le
#print axioms QC.QFTCompile.two_mul_length_compileU
#print axioms QC.QFTCompile.two_mul_length_compileQFT_succ
#print axioms QC.QFTCompile.compile_length_le_sharp
#print axioms QC.QFTCompile.compile_length_poly
#print axioms QC.QFTCompile.encodeOp_injective
#print axioms QC.QFTCompile.encodeOps_injective
#print axioms QC.QFTCompile.decodeOp_encodeOp
#print axioms QC.QFTCompile.decodeList_encodeList
#print axioms QC.QFTCompile.decodeQFT_descQFT
#print axioms QC.QFTCompile.decodeQFT_descQFT_qftMatrix
#print axioms QC.QFTCompile.qft_uniformity_obligation_iff_data
#print axioms QC.QFTCompile.qft_uniform_witness_conditional
#print axioms QC.QFTCompile.qft_uniformity_obligation_conditional
#print axioms QC.QFTCompile.qft_uniform_witness_conditional_general
#print axioms QC.QFTCompile.qft_uniformity_obligation_conditional_general
#print axioms QC.QFTCompile.qft_uniform_witness_seed
#print axioms QC.QFTCompile.not_qftUniformityObligation_zero
end QFTCompile
end QC

namespace QC
namespace QFTDecoder
#print axioms QC.QFTDecoder.qftMatrix_zero
#print axioms QC.QFTDecoder.qftMatrix_ne_zero
#print axioms QC.QFTDecoder.qftDecoder_self
#print axioms QC.QFTDecoder.qftDecoder_other
#print axioms QC.QFTDecoder.qftDecoder_eq_qftMatrix
#print axioms QC.QFTDecoder.qftDecoder_not_familyDecoder
#print axioms QC.QFTDecoder.qftDecoder_fixed
#print axioms QC.QFTDecoder.qftDecoder_ne_zeroDecoder
#print axioms QC.QFTDecoder.qftDecoder_zero_code_fails
#print axioms QC.QFTDecoder.qftDecoderConst_eq_familyDecoder
#print axioms QC.QFTDecoder.qftDecoder_ne_qftDecoderConst
#print axioms QC.QFTDecoder.qftPoly_isPolynomial
#print axioms QC.QFTDecoder.qftDesc_le_poly
#print axioms QC.QFTDecoder.qftUniformWitness
#print axioms QC.QFTDecoder.qftUniformWitnessConst
#print axioms QC.QFTDecoder.qftUniformityObligation_discharged
#print axioms QC.QFTDecoder.qftUniformCircuitFamily
#print axioms QC.QFTDecoder.qftUniformityObligation_data
#print axioms QC.QFTDecoder.qftUniformityObligation_iff_data
#print axioms QC.QFTDecoder.qftUniformityObligationConst_discharged
#print axioms QC.QFTDecoder.qftUniformCircuitFamilyConst
#print axioms QC.QFTDecoder.qftUniformityObligation_zero_fails
#print axioms QC.QFTDecoder.qftFamily_existsUniform_vacuous
end QFTDecoder
end QC

namespace QC
namespace QFTUniformBits
#print axioms QC.QFTUniformBits.uniformWitness_to_bits
#print axioms QC.QFTUniformBits.qftUniformWitnessBits
#print axioms QC.QFTUniformBits.bitLen_zero
#print axioms QC.QFTUniformBits.bitLen_eq_zero_iff
#print axioms QC.QFTUniformBits.bitLen_pos_of_ne_zero
#print axioms QC.QFTUniformBits.lt_two_pow_iff_bitLen_le
#print axioms QC.QFTUniformBits.bitLen_le_iff_lt_pow
#print axioms QC.QFTUniformBits.boundedBits_iff_bitLen
#print axioms QC.QFTUniformBits.uniformWitness_nonempty_to_bits
#print axioms QC.QFTUniformBits.uniformCircuitFamily_to_bits
#print axioms QC.QFTUniformBits.decOpFromRaw?_encOp
#print axioms QC.QFTUniformBits.encOp_injective
#print axioms QC.QFTUniformBits.half_base_eq
#print axioms QC.QFTUniformBits.half_base_ge_five
#print axioms QC.QFTUniformBits.encOp_add_two_le_half_base
#print axioms QC.QFTUniformBits.smallDigit_lt_base
#print axioms QC.QFTUniformBits.compileU_opSmall
#print axioms QC.QFTUniformBits.compileQFT_opSmall
#print axioms QC.QFTUniformBits.fitsBase_eq_true
#print axioms QC.QFTUniformBits.base_eq_two_mul_half
#print axioms QC.QFTUniformBits.base_even
#print axioms QC.QFTUniformBits.base_ge_ten
#print axioms QC.QFTUniformBits.base_ge_two
#print axioms QC.QFTUniformBits.base_pos
#print axioms QC.QFTUniformBits.smallDigit_even
#print axioms QC.QFTUniformBits.baseEnc_lt_base_pow
#print axioms QC.QFTUniformBits.baseEnc_mod
#print axioms QC.QFTUniformBits.baseEnc_div
#print axioms QC.QFTUniformBits.baseEnc_pos_of_ne_nil
#print axioms QC.QFTUniformBits.baseEnc_eq_zero_iff
#print axioms QC.QFTUniformBits.baseEnc_rest_lt
#print axioms QC.QFTUniformBits.baseEnc_even
#print axioms QC.QFTUniformBits.baseDecAux_baseEnc
#print axioms QC.QFTUniformBits.baseDec_baseEnc
#print axioms QC.QFTUniformBits.encList_eq_baseEnc_of_fitsBase
#print axioms QC.QFTUniformBits.encList_eq_fallback_of_fitsBase_false
#print axioms QC.QFTUniformBits.encList_even_of_fitsBase
#print axioms QC.QFTUniformBits.encList_odd_of_fitsBase_false
#print axioms QC.QFTUniformBits.encList_div_two_of_fitsBase_false
#print axioms QC.QFTUniformBits.decList_encList
#print axioms QC.QFTUniformBits.encList_injective
#print axioms QC.QFTUniformBits.decList_nonempty_implies_encList
#print axioms QC.QFTUniformBits.decList_eq_nil_of_not_mem_range
#print axioms QC.QFTUniformBits.encList_lt_pow
#print axioms QC.QFTUniformBits.encList_lt_pow_length
#print axioms QC.QFTUniformBits.baseEnc_ge_base_pow_pred
#print axioms QC.QFTUniformBits.gateDecoder_encList
#print axioms QC.QFTUniformBits.qftDescBits_lt_pow
#print axioms QC.QFTUniformBits.gateDecoder_desc
#print axioms QC.QFTUniformBits.isPolynomial_w
#print axioms QC.QFTUniformBits.qftPolyBits_le_cubic
#print axioms QC.QFTUniformBits.qftPolyBits_isPolynomial
#print axioms QC.QFTUniformBits.qftUniformityObligationBits
#print axioms QC.QFTUniformBits.qftUniformityObligationBits_discharged
#print axioms QC.QFTUniformBits.compileQFT_length_ge
#print axioms QC.QFTUniformBits.qftDescBits_ge_pow
#print axioms QC.QFTUniformBits.qftDescBits_not_isPolynomial
#print axioms QC.QFTUniformBits.not_exists_polynomial_bound_qftDescBits
#print axioms QC.QFTUniformBits.encList_compileQFT_not_polynomial_bounded
#print axioms QC.QFTUniformBits.qftPolyBits_lt_qftDescBits_two
#print axioms QC.QFTUniformBits.bounded_value_not_bits
#print axioms QC.QFTUniformBits.no_old_witness_with_qftDescBits
#print axioms QC.QFTUniformBits.qft_uniform_witness_conditional_old_bound_unsat
end QFTUniformBits
end QC

namespace QC
namespace SwapDecomp
#print axioms QC.SwapDecomp.swapBits_lt
#print axioms QC.SwapDecomp.swapBits_involutive
#print axioms QC.SwapDecomp.swapBits_self
#print axioms QC.SwapDecomp.swapBits_comm
#print axioms QC.SwapDecomp.swapMat_apply_self
#print axioms QC.SwapDecomp.swapMat_involutive
#print axioms QC.SwapDecomp.swapMat_mul_apply
#print axioms QC.SwapDecomp.revPairAt_lt
#print axioms QC.SwapDecomp.revPairs_length
#print axioms QC.SwapDecomp.bitRevAux_eq_swap_prod
#print axioms QC.SwapDecomp.revMat_eq_prod_swapMat
#print axioms QC.SwapDecomp.revPairs_length_le
#print axioms QC.SwapDecomp.qftMatrix_eq_swap_prod_mul_compileU
#print axioms QC.SwapDecomp.eval_compileQFTSwap
#print axioms QC.SwapDecomp.compileQFTSwap_length_eq
#print axioms QC.SwapDecomp.compileQFTSwap_gate_count
#print axioms QC.SwapDecomp.compileQFTSwap_gate_count_le
#print axioms QC.SwapDecomp.swap_eq_three_cnot
end SwapDecomp
end QC

namespace QC
namespace InputMarked
#print axioms branch_implies_read_token
#print axioms read_data_unique
#print axioms read_token_branch
#print axioms branch_iff_read_token
#print axioms token_reachable_from_input
#print axioms branch_implies_input_token
#print axioms branch_requires_initial_token
#print axioms no_token_reachable_of_start
#print axioms noImag_start_reach
#print axioms noImag_no_trigger
#print axioms noImag_no_trigger_general
#print axioms noImag_reach_unique
#print axioms noImag_reach_unique_general
#print axioms noImag_no_branchStep
#print axioms noImag_no_branchStep_general
#print axioms noImag_kappaLeFrom_zero_iff_rhs
#print axioms noImag_kappaLeFrom_zero
#print axioms noImag_kappaLeFrom_zero_general
#print axioms noImag_run_kappa_zero
#print axioms noImag_run_kappa_zero_general
#print axioms noImag_iff_no_token
#print axioms no_twoOutcomes_of_noImag
#print axioms no_acceptRejectAmbiguity_of_noImag
#print axioms twoOutcomes_requires_marked_input
#print axioms acceptRejectAmbiguity_requires_marked_input
#print axioms branch_step_requires_initial_token
#print axioms accepting_branch_requires_marked_input
#print axioms no_branchStep_from_start
#print axioms no_twoOutcomes_from_start
#print axioms no_acceptRejectAmbiguity_from_start
#print axioms separation_requires_marked_input
#print axioms no_unmarked_guessing_from_start
#print axioms input_marked_nondeterminism
#print axioms P_eq_NP_unmarked
#print axioms InNP_to_InP
#print axioms InP_to_InNP
#print axioms no_PNP_separation_from_unmarked_inputs
#print axioms Machine.toMachineFree
#print axioms freeMachine
#print axioms freeMachine_start_branch
#print axioms freeMachine_not_quiet
#print axioms noImag_reach_unique_fails_without_quiet
#print axioms freeMachine_start_freeBranchStep
end InputMarked
end QC

namespace QC
namespace BQPAtmFixed
#print axioms imScanner_inP
#print axioms imCheck_computablePred
#print axioms probAccept_imCheck_ge_iff
#print axioms containsImTrueAligned_in_BPP_atm_prob
#print axioms containsImTrue_in_BPP_atm_prob
#print axioms containsImTrueAligned_in_BPP_atm_prob_eff
#print axioms BPP_atm_prob_nonempty
#print axioms containsImTrueAligned_not_in_P_atm
#print axioms exists_BPP_atm_prob_not_P_atm
#print axioms BPP_atm_prob_not_subset_P_atm
#print axioms P_atm_neq_BPP_atm_prob
#print axioms inP_LocalFin_eq_accLang
#print axioms uncountable_alignedDomain_power
#print axioms range_threshOnAligned_eq_univ_of_top
#print axioms BPP_atm_prob_ne_top
#print axioms BPP_atm_prob_eff_ne_top
#print axioms BPP_atm_prob_eq_eff_of_bridge
#print axioms BPP_atm_prob_neq_univ
#print axioms BPP_atm_prob_neq_old_BQP_F_aligned
end BQPAtmFixed
end QC

/-! ## BPPAtm 审计（v1.46 引入 BPP） -/

namespace QC
namespace BPPAtm
#print axioms pairWord_ne_nil
#print axioms probAccept_of_all
#print axioms probAccept_of_none
#print axioms probAccept_compl
#print axioms probAccept_cast_eq
#print axioms sum_indicator_eq_probAccept
#print axioms BPP_atm_uni_gap_iff_threshold
#print axioms BPP_atm_uni_subset_BPP_atm_prob
#print axioms BPP_atm_uni_empty
#print axioms BPP_atm_uni_univ
#print axioms BPP_atm_uni_nonempty
#print axioms InP_Classical_compl
#print axioms InP_LocalFin_compl
#print axioms EffectiveCheck_compl
#print axioms BPP_atm_uni_complement
#print axioms containsImTrueAligned_in_BPP_atm_uni
#print axioms containsImTrueAligned_not_in_P_atm
#print axioms exists_BPP_atm_uni_not_P_atm
#print axioms BPP_atm_uni_not_subset_P_atm
#print axioms P_atm_neq_BPP_atm_uni
#print axioms BPP_atm_uni_ne_top
#print axioms BPP_atm_uni_neq_univ
#print axioms BPP_atm_uni_neq_old_BQP_F_aligned
#print axioms BPP_atm_uni_ne_old_BQP
#print axioms uniformPointAmp_normSq
#print axioms acceptOfCheck_toBits_bitsOf
#print axioms ampAcceptMass_bppAmpVerifier
#print axioms BPP_atm_uni_subset_BQP_atm_amp
#print axioms BQP_atm_amp_top
#print axioms BPP_atm_uni_neq_BQP_atm_amp
#print axioms randProbAccept_zero_of_true
#print axioms randProbAccept_zero_of_false
#print axioms anyImBit_randPairWord_nil
#print axioms containsImTrueAligned_in_BPP_atm
#print axioms BPP_atm_nonempty
#print axioms BPP_atm_linear_subset_BPP_atm
#print axioms probAccept_eq_randProbAccept_of_agree
#print axioms BPP_atm_linear_subset_BPP_atm_uni_of_compiler
#print axioms BPP_atm_uni_subset_BPP_atm_of_compiler
#print axioms randProbAcceptU_id
#print axioms BPP_atm_uni_iff_unary_linear
#print axioms BPP_atm_uni_subset_BPP_atm_unary
#print axioms BPP_atm_unary_linear_subset_BPP_atm_uni
#print axioms containsImTrueAligned_in_BPP_atm_unary
#print axioms BPP_atm_uni_of_check_indep_of_v
#print axioms P_localFin_subset_BPP_atm_uni_of_check_compiler
#print axioms P_localFin_atm_subset_BPP_atm_uni_of_check_compiler
end BPPAtm
end QC

/-! ## BQPAtm 审计（v1.47 忠实 BQP） -/

namespace QC
namespace BQPAtm
#print axioms evalInstr_unitary
#print axioms evalCircuit_unitary
#print axioms singleAt_H_unitary
#print axioms singleAt_X_unitary
#print axioms singleAt_Z_unitary
#print axioms singleAt_T_unitary
#print axioms cnot_unitary
#print axioms swap_unitary
#print axioms bornAccept_nonneg
#print axioms bornAccept_le_one
#print axioms bornAccept_nil
#print axioms bornAccept_xInstr
#print axioms bornAccept_prepend_X
#print axioms decodeCodeList_encode
#print axioms rawFamily_reads_halting
#print axioms empty_mem_BQP_atm
#print axioms univ_mem_BQP_atm
#print axioms BQP_atm_complement
#print axioms BQP_atm_nonempty
#print axioms BQP_atm_empty
#print axioms BQP_atm_univ
#print axioms BQP_atm_ne_top
#print axioms BQP_atm_neq_univ
#print axioms BQP_atm_neq_old_IsBQP_aligned
#print axioms BQP_atm_neq_old_BQP_F_aligned
end BQPAtm
end QC

/-! ## BQPAtmAnc 审计（v1.48 多辅助位 BQP + OR 电路） -/

namespace QC
namespace BQPAtmAnc
#print axioms evalInstrA_unitary
#print axioms evalCircuitA_unitary
#print axioms bornAcceptA_nonneg
#print axioms bornAcceptA_le_one
#print axioms bornAcceptA_nil
#print axioms bornAcceptA_xInstr
#print axioms bornAcceptA_prepend_X
#print axioms evalCircuitA_orFamily
#print axioms bornAcceptA_orFamily
#print axioms bornAcceptA_orFamily_aligned
#print axioms BQP_atm_subset_BQP_atm_wide
#print axioms BQP_atm_subset_BQP_atm_wide_set
#print axioms empty_mem_BQP_atm_wide
#print axioms univ_mem_BQP_atm_wide
#print axioms BQP_atm_wide_empty
#print axioms BQP_atm_wide_univ
#print axioms BQP_atm_wide_complement
#print axioms BQP_atm_wide_ne_top
#print axioms BQP_atm_wide_neq_univ
#print axioms containsImTrueAligned_in_BQP_atm_wide_of_compiles
#print axioms P_atm_neq_BQP_atm_wide_of_compiles
#print axioms containsImTrueAligned_in_BQP_atm_wide_of_exists_compiles
#print axioms P_atm_neq_BQP_atm_wide_of_exists_compiles
#print axioms containsImTrueAligned_not_in_P_atm
end BQPAtmAnc
end QC

/-! ## BQPAtmAncCompile 审计（v1.49 OR 编译器 → 无条件 P_atm ≠ BQP_atm_wide） -/

namespace QC
namespace BQPAtmAncCompile
#print axioms orTM_halts
#print axioms orTM_halting_tape
#print axioms orTM_timeBounded
#print axioms decodeBitsA_orCode
#print axioms compiledFamilyA_orCodeWith
#print axioms compiledFamilyA_orCodeWith_of_le
#print axioms orCodeWith_timeBounded
#print axioms orFamily_compiles
#print axioms orFamily_compiles_of_le
#print axioms containsImTrueAligned_in_BQP_atm_wide
#print axioms P_atm_neq_BQP_atm_wide
end BQPAtmAncCompile
end QC

/-! ## BQPAtmGen 审计（v1.50 通用显式码格式） -/

namespace QC
namespace BQPAtmGen
#print axioms decodeBlock_encodeBlock
#print axioms decodeExplicit_encodeExplicit
#print axioms decodeGen_encodeExplicit
#print axioms decodeGen_orCode
#print axioms decodeGen_orCode_eq_decodeBitsA
#print axioms compiledFamilyG_toGen
#print axioms BQP_atm_wide_subset_BQP_atm_gen
#print axioms BQP_atm_subset_BQP_atm_gen
#print axioms BQP_atm_gen_empty
#print axioms BQP_atm_gen_univ
#print axioms BQP_atm_gen_complement
#print axioms BQP_atm_gen_ne_top
#print axioms BQP_atm_gen_neq_univ
#print axioms compiledFamilyG_orCodeG
#print axioms compiledFamilyG_orCodeG_eq_compiledFamilyA
#print axioms orFamily_compilesG
#print axioms containsImTrueAligned_in_BQP_atm_gen
#print axioms P_atm_neq_BQP_atm_gen
#print axioms parityCode_decodes
#print axioms encodeExplicit_length_le
#print axioms compiledFamilyG_explicit_of_tape
#print axioms rawFamily_length_le
#print axioms legacy_compiledFamily_length_le
#print axioms decodeCodeList_length_le_size_size
#print axioms decodeCodeList_length_le_of_lt_two_pow
end BQPAtmGen
end QC

/-! ## ParitySep 审计（v1.51 parity 见证：非结构性分离 P_atm ≠ BQP_atm_gen） -/

namespace QC
namespace ParitySep
#print axioms w1_eq
#print axioms w2_eq
#print axioms z4_eq
#print axioms w1_aligned
#print axioms w2_aligned
#print axioms z4_aligned
#print axioms reParity_w1
#print axioms reParity_w2
#print axioms evenParity_w1
#print axioms evenParity_z4
#print axioms tapeReachable_head_bound_of_token
#print axioms tapeAccepts_of_token_source
#print axioms restricted_tapeAccepts_congr_of_token
#print axioms restricted_tapeAccepts_w1_w2
#print axioms not_in_P_atm_of_token_source
#print axioms reParity_not_in_P_atm
#print axioms evenParity_not_in_P_atm
#print axioms decodeBitsA_reCode
#print axioms reFamily_length_le
#print axioms map_odd_testBit_eq_re_reverse
#print axioms reParity_iff_xor_odd
#print axioms reControls_map_testBit
#print axioms xor_reControls
#print axioms permOfPhys_cnot_to_top_gen
#print axioms bornAcceptA_reFamily
#print axioms bitOf
#print axioms parity
#print axioms parity_eq_true_iff_reParity
#print axioms parity_w1
#print axioms parity_w2
#print axioms bornAcceptA_reFamily_parity
#print axioms blockBits_eq_parityBlockBits
#print axioms parityTM
#print axioms parityInit
#print axioms parityTM_run_exact
#print axioms parityTM_timeBounded
#print axioms parityTM_run_timePoly
#print axioms tapeBits_parityTM
#print axioms compiledFamilyA_reCompilerCode
#print axioms PCompilesA_reCompilerCode
#print axioms reFamilyCC_length_le
#print axioms PCompilesA_reCompilerCode_cc
#print axioms bornAcceptWide_reCompilerCode_cc
#print axioms reParity_in_BQP_atm_wide
#print axioms reParity_in_BQP_atm_gen
#print axioms P_atm_neq_BQP_atm_gen_parity
end ParitySep
end QC

/-! ## BQPAtmUniform 审计（v1.55 通用 TM 写入器/均匀性接口） -/

namespace QC
namespace BQPAtmUniform
#print axioms compiledFamilyG_eq_postInstrs_append_of_explicitWriter
#print axioms PCompilesG_of_explicitWriter
#print axioms PCompilesG_of_explicitWriter_nil
#print axioms PCompilesG_iff_decodedWriter
#print axioms PCompilesG_iff_explicitWriter
#print axioms PCompilesG_iff_explicitWriter_nil
#print axioms orCodeG_not_explicitWriter
#print axioms not_PCompilesG_iff_explicitWriter
#print axioms not_ExplicitTapeOnly_orCodeG
#print axioms UniformExplicitFamily.compiledFamily_length_le
#print axioms uniform_iff_explicit_gen
#print axioms BQP_atm_gen_explicit_subset_gen
#print axioms UniformBQP_subset_BQP_atm_gen
#print axioms BQP_atm_gen_fmt_explicit_subset_gen
#print axioms BQP_atm_gen_explicit_subset_fmt_explicit
#print axioms UniformBQP_subset_BQP_atm_gen_fmt_explicit
#print axioms BQP_atm_gen_explicit_ne_top
#print axioms UniformBQP_ne_top
#print axioms emptyWriter_run3
#print axioms tapeBits_emptyWriter_run3
#print axioms emptyCodeG_explicitWriter
#print axioms emptyCodeG_timeBounded
#print axioms bornAccept_emptyU
#print axioms emptyXCodeG_compiledFamily
#print axioms bornAccept_emptyXU
#print axioms UniformBQP_empty
#print axioms UniformBQP_univ
#print axioms containsImTrueAligned_in_BQP_atm_gen_fmt_explicit
#print axioms parityFamilyOf_zero
#print axioms PCompilesG_parity_of_explicitWriter
#print axioms PCompilesG_parity_of_explicitWriter_nil
end BQPAtmUniform
end QC

/-! ## ShorBQP 审计（v1.55 Shor → 忠实 BQP 的条件桥） -/

namespace QC
namespace ShorBQP
#print axioms QC.ShorBQP.encN_injective
#print axioms QC.ShorBQP.decN_encN
#print axioms QC.ShorBQP.factorLang_encN
#print axioms QC.ShorBQP.shor_mass_ge_phi
#print axioms QC.ShorBQP.shor_choice_ge_phi
#print axioms QC.ShorBQP.exists_shor_choice_ge_phi
#print axioms QC.ShorBQP.shor_choice_repeat_bound
#print axioms QC.ShorBQP.shor_chain_lower_bounds
#print axioms QC.ShorBQP.shor_end_to_end_mass_factor
#print axioms QC.ShorBQP.exists_choice_with_repeat_of_shor
#print axioms QC.ShorBQP.factorInBQP_shor_end_to_end_phi
#print axioms QC.ShorBQP.failProb_ceil_two_div_le_third
#print axioms QC.ShorBQP.failProb_phi_div_explicit
#print axioms QC.ShorBQP.shor_choice_repeat_third
#print axioms QC.ShorBQP.shor_mass_repeat_third
#print axioms QC.ShorBQP.amplification_phi_elementary
#print axioms QC.ShorBQP.amplification_phi_poly_conditional
#print axioms QC.ShorBQP.amplification_phi_poly_in_n
#print axioms QC.ShorBQP.card_acceptSet
#print axioms QC.ShorBQP.bornAcceptA_eq_mass_of_aligned
#print axioms QC.ShorBQP.ShorGateRealization.bornAccept_eq_mass
#print axioms QC.ShorBQP.ShorGateRealization.bornAccept_ge_phi
#print axioms QC.ShorBQP.orderOf_le_N
#print axioms QC.ShorBQP.two_mul_sq_le_two_pow_shorN
#print axioms QC.ShorBQP.BQP_atm_gen_iff_gap_two_thirds
#print axioms QC.ShorBQP.BQP_atm_gen_gap_mono
#print axioms QC.ShorBQP.BQP_atm_gen_of_lowerGap_ge_two_thirds
#print axioms QC.ShorBQP.UniformCompiler.mass_le_shorN
#print axioms QC.ShorBQP.uniformCompiler_semiprime_lower
#print axioms QC.ShorBQP.uniformCompiler_lowerGap_components
#print axioms QC.ShorBQP.uniformCompiler_lowerGap
#print axioms QC.ShorBQP.factorLang_mem_BQP_atm_gen
#print axioms QC.ShorBQP.factorLang_mem_BQP_atm_gen_of_ge_two_thirds
#print axioms QC.ShorBQP.hadamardTop_realized
#print axioms QC.ShorBQP.evalCircuitA_bitRevInstr
#print axioms QC.ShorBQP.bitRev_realized
end ShorBQP
end QC

/-! ## ToffoliDecomp 审计（v1.55 电路伴随 + Toffoli 分解） -/

namespace QC
namespace ToffoliDecomp
#print axioms QC.ToffoliDecomp.evalCircuitA_invInstr
#print axioms QC.ToffoliDecomp.evalCircuitA_invInstr_mul
#print axioms QC.ToffoliDecomp.evalInstrA_mul_evalCircuitA_invInstr
#print axioms QC.ToffoliDecomp.evalCircuitA_invCircuit
#print axioms QC.ToffoliDecomp.evalCircuitA_invCircuit_mul
#print axioms QC.ToffoliDecomp.evalCircuitA_mul_invCircuit
#print axioms QC.ToffoliDecomp.evalCircuitA_invCircuit_append
#print axioms QC.ToffoliDecomp.evalCircuitA_append_invCircuit
#print axioms QC.ToffoliDecomp.toffoliDecomp_length
#print axioms QC.ToffoliDecomp.evalCircuitA_toffoliDecomp
#print axioms QC.ToffoliDecomp.evalCircuitA_toffoliDecomp_apply
end ToffoliDecomp
end QC

/-! ## BPPBQP 审计（v1.55 P⊆BPP 无条件；可逆经典 ⊆ BQP_atm_gen） -/

namespace QC
namespace BPPBQP
#print axioms pairCheckCompiler
#print axioms pairLang_inP_Classical
#print axioms pairLang_pairWord_iff
#print axioms P_localFin_atm_subset_BPP_atm_uni
#print axioms P_localFin_atm_subset_BPP_atm_prob
#print axioms P_localFin_atm_subset_BPP_atm_prob_eff_of_bridge
#print axioms revAccept_bornAccept
#print axioms RevClassical_subset_BQP_atm_gen
#print axioms P_localFin_atm_subset_BQP_atm_gen_of_rev_compiler
end BPPBQP
end QC

/-! ## BPPRand 审计（v1.55 BPP_atm_uni 时间口径缺陷；忠实 BPP_atm ≠ P_atm） -/

namespace QC
namespace BPPRand
#print axioms P_atm_neq_BPP_atm
#print axioms BPP_atm_not_subset_P_atm
end BPPRand
end QC

/-! ## BQPAtmSep 审计（v1.57 lastImTrue 见证 + 条件 P_atm ≠ BQP_atm + seqTM q160 停机/目标不一致负结果） -/

namespace QC
namespace BQPAtmSep
#print axioms lastImTrue_not_in_P_atm
#print axioms bornAccept_lastImTrue
#print axioms lastImTrue_in_BQP_atm_of_compiles
#print axioms P_atm_neq_BQP_atm_of_compiles
#print axioms seqTM_m0_run
#print axioms setup_run
#print axioms phase0_run
#print axioms tri_run
#print axioms segment2_run
#print axioms phase1_run
#print axioms segment3_run
#print axioms counter_run
#print axioms q146_run
#print axioms q145_run
#print axioms inc_unit
#print axioms inc_from_zero
#print axioms round_inner
#print axioms round_end
#print axioms odo_rounds
#print axioms odo_run
#print axioms seqTM_run

end BQPAtmSep
end QC

/-! ## BQPAtmSepConst 审计（v1.56 无条件 P_atm ≠ BQP_atm：last4ImTrue + 常数码编译器） -/

namespace QC
namespace BQPAtmSepConst
#print axioms last4ImTrue_not_in_P_atm
#print axioms bornAccept_constFamily
#print axioms constBits_length
#print axioms bitsToNat_constBits
#print axioms decodeList_constCode
#print axioms rawFamily_constTM
#print axioms constTM_halts
#print axioms constTM_timeBounded
#print axioms constFamily_compiles
#print axioms last4ImTrue_in_BQP_atm
#print axioms P_atm_neq_BQP_atm
end BQPAtmSepConst
end QC

