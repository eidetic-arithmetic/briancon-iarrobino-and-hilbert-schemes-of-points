import AffineTestComparison
import MeshFiniteChartClosure
import PresentedQuotAffineSheaf
import PresentedQuotientPrimaryOpen
import MeshFiniteBlockAlgebraicSequence
import PresentedQuotAffineEquivalence
import MeshFiniteBlockFamily
import PresentedQuotAffineReconstruction
import MeshFiniteBlockPlanes
import PresentedQuotKernelDescent
import PrincipalBasisDescent
import PrimaryJetSplitEncoding
import AllFields
import AffineSheafQuotient
import AffineSheafFiniteSupport
import PresentedQuotBasisNeighborhood
import PresentedQuotAffineTest
import PresentedQuotientPrimaryChart
import PresentedQuotientSheaf
import InitialRelationRank
import MeshFirstObstruction
import MeshFiniteBlockInitial
import MeshFiniteBlockRay
import MeshPrimaryExactSplit
import PrimaryJetAmbient
import PrimaryJetCRTCertificate
import PrimaryJetFiber
import PrimaryJetIntrinsicSpread
import PrimaryJetQuotientTransport
import PrimaryJetRetention
import PrimaryJetWordSpread
import PrimaryJetWords
import QuotPrincipalKernelRefinement
import QuotPrincipalTransitionRefinement
import QuotSupportOpenRefinement
import RelativeQuotAmbientRefinement
import RelativeQuotRefinement
import SmoothPrimaryJetDimension
import SmoothPrimaryJetOpen
import QuotPrincipalTransitionComposition
import PrimaryJetPolynomialWitnesses
import SmoothPresentedGenericRigidity
import SmoothPresentedHilbert
import PresentedQuotPrincipalCutIso
import RelativeQuotDimension
import MeshPrimaryDepth
import MeshPrimaryComplement
import WholeSupportOpen
import RelativeQuotPrincipalMaps
import RelativeQuotSupport
import PresentedQuotPrincipalCocycle
import QuotPrincipalRefinement
import QuotSupportKernelCompare
import LocalizedQuotBasisCover
import MeshPolynomialSpread
import QuotSupportMembership
import QuotSupportGluing
import PresentedQuotPrincipalOverlap
import QuotOverlapAtlas
import SmoothPrimaryInjectionResult
import SmoothFrameNaturality
import PresentedQuotPrincipalRepresented
import PresentedQuotRechart
import FiniteOverlapNeighborhood
import SmoothJetIdeal
import SmoothMovingRigidity
import SmoothQuasiProjectiveModels
import SmoothBasisTransitions
import PresentedQuotPrincipalKernel
import FiniteQuasiProjectiveNeighborhood
import SmoothSupportOpenness
import SmoothAffineGeometricBounds
import SmoothBundleTrivialization
import SmoothQuotCover
import SmoothAffinePresentedBounds
import SmoothPresentedBounds
import SmoothAwayCoordinates
import SmoothAffineLocalChart
import SmoothQuotCover
import MeshBlockSequence
import PresentedQuotientCharts
import SmoothPresentedUpper
import MeshHilbertProfile
import SmoothAffineDescent
import PresentedQuotientPoints
import MeshMovingPrimaryJetOpen
import SmoothAffineLengths
import MeshMovingPrimaryOpen
import MeshIntrinsicJet
import SmoothSupportBounds
import SmoothPunctualGluing
import SmoothRelativeJets
import SmoothSupportGluing
import MeshBlockLayers
import MeshBlockPadding
import MeshMovingRigidity
import MeshPunctualRigidity
import MeshPunctualGeneral
import MeshPunctualFatPoint
import SmoothPunctualCharts
import MeshFreeQuotientObstruction
import SmoothBundleJets
import SmoothJetQuotients
import MeshUniformRigidity
import SmoothSchemeJets
import MeshRigidityUniform
import MeshCentralSharp
import MeshChartIdeal
import MeshChartRigidity
import MeshAffineBounds
import MeshAffineUpper
import MeshSelected
import MeshCentralScales
import MeshErrors
import MeshGoodReady
import MeshCentralToUpper
import MeshRootSetup
import MeshSupportTail
import MeshSupportConcentration
import MeshGoodBudget
import MeshCentralBudget
import MeshPositiveScales
import MeshVolume
import MeshJetExtract
import MeshSmall
import MeshTiling
import MeshRankStability
import MeshJetRigidity
import MeshPositiveParent
import MeshDyadic
import MeshStaircaseFit
import MeshPositiveWindow
import MeshBadCells
import MeshFlatCells
import MeshRigidity
import MeshToScheme
import MeshBranchCost
import MeshExterior
import MeshStaircase
import MeshOptimize
import MeshPositions
import MeshInterior
import MeshScore
import MeshRectangles
import MeshCarry
import MeshCapacity
import SchemePieces
import Pieces
import SortedFamily
import BranchBound
import TwoPlanes
import GluingCost
import OnePlane
import SingleBranch
import ProjectedCross
import PlaneFlag
import FlagIndex
import SchemeBand
import BorelBox
import GridCost
import BoxSparse
import MovingSupport
import FilteredPoint
import SpecialFiber

set_option format.width 160

open HilbertQuarter

#check QuotScheme.all_fields_lower
#check AffineSheafQuotient.kernelEquiv
#check AffineSheafQuotient.same_iff_kernel_eq
#check AffineSheafQuotient.finite_annihilator_support
#check Box.firstRelation_residue_rank
#check Box.minimumBlockInitialSpace
#check Box.firstRelation_jet_rank
#check Box.firstRelation_obstruction_minimum
#check Box.firstRelation_obstruction_attained
#check PrimaryCertificate.free_of_independent_columns
#check PrimaryCertificate.exists_primary_certificate
#check PrimaryCertificate.span_wordScalars
#check PrimaryCertificate.jet_words_span
#check PrimaryCertificate.retainedColumns_map
#check PrimaryCertificate.wordProduct_action
#check PrimaryCertificate.primary_word_columns_on_basicOpen
#check PrimaryCertificate.primary_words_with_generators_on_basicOpen
#check PrimaryCertificate.IsPrimary.inherits_ambient_action
#check PrimaryCertificate.IsPrimary.marked_ambient_point
#check PrimaryCertificate.free_intrinsic_of_retained_columns
#check PrimaryCertificate.retained_columns_of_free
#check PrimaryCertificate.primary_free_intrinsic_on_basicOpen
#check SmoothJets.smoothAffine_jet_finrank_eq
#check SmoothJets.smoothAffine_jet_finite_of_point
#check QuotScheme.principalSupportDet_refine
#check QuotScheme.supportedKernel_refine_mem
#check QuotScheme.supportedKernel_refine_span
#check QuotScheme.supportOverlapOpen_basic
#check QuotScheme.supportOverlapOpen_inf
#check QuotScheme.principalSupportOpen_mul
#check QuotScheme.exists_short_principal_word_basis
#check QuotScheme.exists_presentedChart_principal
#check PrimaryCertificate.smooth_primary_free_on_basicOpen
#check PrimaryCertificate.exists_crt_primary_certificate
#check QuotScheme.AmbientModel.principalAlgEquiv_refine
#check QuotScheme.principalSupportTransition_refine_of_ambient
#check QuotScheme.exists_presentedAffineTestMap
#check QuotScheme.quotientActionKernel_baseChange
#check QuotScheme.principalSheafQuotientAffinePoints
#check QuotScheme.presentedSheafFieldPoints
#check QuotScheme.exists_presentedTensorChartEquiv
#check QuotScheme.presentedCoordinateMatrix_natural
#check QuotScheme.AmbientModel.common_principal_mul
#check QuotScheme.FramedModel.principalQuotIso_refine
#check Box.extendedBlockRay_length
#check Box.blockFirstLayer_finrank_eq_of_compatible
#check Box.blockFirstLayer_free
#check Box.retainedPlane_initial_minimum
#check Box.retainedPlane_first_failure
#check Box.retainedPlane_length
#check Box.retainedPlane_kernel_injective
#check Box.retainedPlane_parameter_family
#check PrincipalKernelDescent.intersection_unique
#check PrincipalKernelDescent.finite_projective_rank_of_principal_bases
#check QuotScheme.exists_polynomialKernel_descent
#check QuotScheme.exists_presentedAffineKernel
#check Mesh.finiteDepth_obstructed_family
#check QuotScheme.exists_presentedAffineQuotient
#check QuotScheme.affinePresentedQuotientEquiv
#check QuotScheme.affinePresentedQuotientEquiv_natural
#check PrimaryCertificate.polynomialSplit_eval
#check PrimaryCertificate.depthQuotientEquiv_larger
#check QuotScheme.principalSupportTransition_trans
#check PrimaryCertificate.lift_primary_jet_action
#check QuotScheme.smooth_affine_generic_primary_rigidity
#check HilbertScheme.presentedFieldIdeals
#check HilbertScheme.smooth_presented_dimension_bounds
#check QuotScheme.principalTransitionCutIso
#check QuotScheme.principalTransitionMorphism_open
#check QuotScheme.relative_dimension_bounds_of_wholeSupport
#check PrimaryCertificate.span_depthColumns_eq_intrinsic
#check QuotScheme.FramedModel.principalQuotIso
#check QuotScheme.principalSupportTransitionIso
#check QuotScheme.principalSupportTransition_realize
#check QuotScheme.principalSupportIsoOfPresentation
#check wholeSupportOpen_pullback
#check PrimaryCertificate.primary_matrix_on_basicOpen
#check PrimaryCertificate.IsPrimary.range_eq_generalized
#check QuotScheme.AmbientModel.commonOpens_eq_overlap
#check QuotScheme.AmbientModel.principalAlgEquiv_trans
#check QuotScheme.exists_framed_model
#check QuotScheme.FramedModel.principalQuotChartMap
#check QuotScheme.principalTransitionPoints_comp
#check QuotScheme.principalSupportRealize_eq_iff_kernel
#check QuotScheme.exists_localizedTransitionBasis
#check AlgebraicSpread.finite_polynomial_quotientColumns
#check QuotScheme.exists_supportOverlapOpen_iff
#check QuotScheme.principalSupportCover
#check QuotScheme.principalTransitionPoints_natural
#check QuotScheme.QuotOverlapAtlas.glued_equal_iff
#check QuotScheme.QuotOverlapAtlas.dimension_bounds
#check SmoothJets.smooth_affine_primary_rigidity
#check SmoothJets.reframeQuotient_extend
#check QuotScheme.principalSupportKernels_natural
#check QuotScheme.rechart_presented_action
#check smooth_projective_finite_support_sheaf_model
#check exists_common_principal_finite
#check SmoothJets.jetCoordinates_map_maximal
#check SmoothJets.smooth_affine_point_rigidity
#check smooth_projective_finite_support_model
#check smooth_affine_bundle_model_at_support
#check SmoothJets.kernelInBundleBasis_reframe
#check QuotScheme.principalSupport_factor_iff
#check QuotScheme.supportedKernel_natural
#check immersion_proj_finite_points_affine
#check SmoothJets.affine_support_exact_open
#check QuotScheme.smooth_presented_dimension_bounds_nontrivial
#check SmoothJets.exists_principal_bundle_frame_at_points
#check QuotScheme.smooth_covered_dimension_bounds
#check QuotScheme.smooth_presented_dimension_bounds
#check QuotScheme.smooth_presented_upper
#check Mesh.oneBlock_polynomial_asymptotic
#check QuotScheme.standard_smooth_presented_dimension_bounds
#check Mesh.oneBlock_obstructed_asymptotic
#check SmoothJets.awayPointedJetEquiv_natural
#check SmoothJets.smoothAffine_local_chart
#check QuotScheme.standard_smooth_covered_upper
#check QuotScheme.presentedBasisChart
#check QuotScheme.standard_smooth_presented_upper
#check QuotScheme.presentedRepresents
#check QuotScheme.presentedTensorPoints_natural
#check SmoothJets.presentedBaseChange_tmul
#check Box.chart_profile_distance_by_layer
#check QuotScheme.presentedFieldPoints
#check QuotScheme.ClosedConditions.cutPresentation
#check SmoothJets.affine_quotientSupportDescent
#check SmoothJets.glueSupport_coefficient_span
#check SmoothJets.pointedJetEquiv_natural
#check MeshSupport.uniform_moving_primary_jet_family
#check SplitSpecialization.primaryPositionJetAlgebraMap_injective
#check SmoothJets.affine_support_exact
#check MeshSupport.uniform_moving_primary_family
#check Box.intrinsic_free_jets
#check Box.defect_of_free_jet
#check SmoothJets.smooth_dimension_bounds_from_support_charts
#check SmoothJets.smooth_support_descends
#check SmoothJets.Coordinates.fieldEquiv
#check SmoothJets.standardSmooth_relativeJet
#check SmoothJets.glueSupport_map_eq
#check Box.blockTopQuotient_length
#check Box.blockPadding_length
#check MeshSupport.uniform_moving_rigidity
#check Mesh.punctual_rigidity
#check Mesh.uniform_punctual_integral_family
#check Mesh.punctual_hilbert_fat_point
#check Box.kernel_le_power_of_full_jet
#check SmoothJets.smooth_punctual_atlas
#check Box.jet_block_no_surjection
#check SmoothJets.smooth_bundle_jet
#check SmoothJets.freeQuotientKernelsEquiv
#check Mesh.uniform_punctual_rigidity
#check SmoothJets.smooth_stalk_jet
#check SmoothJets.smooth_neighborhood_iso
#check MeshSupport.chart_count_at_support_equiv
#check Mesh.strict_central_estimate
#check Mesh.strict_scalar_mesh
#check Mesh.CentralReady.central_rigidity_area
#check MeshRigidity.AlignedCubes.area_deficit
#check Box.chartJetRank
#check Box.chartTail_eq_power
#check Mesh.chart_jet_defect_from_mesh
#check QuotScheme.affine_dimension_bounds
#check HilbertScheme.affine_dimension_bounds
#check Mesh.affineLeadingDimension_eq
#check Mesh.affineLeadingDimension_rank_one
#check Mesh.central_estimate
#check Mesh.scalar_mesh
#check QuotScheme.affine_upper
#check Mesh.CentralReady.central_instance
#check Mesh.central_knobs
#check Mesh.root_parent_fraction
#check MeshSupport.chart_concentration
#check MeshSupport.chart_count_at_support
#check Mesh.CentralReady.joint_positive_ready
#check Mesh.sqrt_spill
#check Mesh.area_eventually
#check Mesh.central_to_scalar
#check Mesh.uniform_upper
#check Mesh.root_select
#check Mesh.CentralReady.central_data
#check Mesh.CentralReady.joint_positive
#check Mesh.point_charge
#check Mesh.weighted_average_rectangle
#check Box.ground_jet_positions
#check Box.positionJetMap_intertwines
#check QuotScheme.charged_upper
#check Mesh.small_plan
#check Mesh.child_rounding_inside
#check Box.jet_defect_of_dimension
#check Mesh.Staircase.positive_parent_center
#check Mesh.exterior_boxes
#check Mesh.positiveCopies_relative
#check Mesh.sum_bad_grid_price_scaled
#check MeshRigidity.rectangle_gap
#check QuotScheme.upper_from_mesh
#check QuotScheme.joined_from_local
#check MeshAssignment.branch_cost
#check Mesh.exterior_exponent
#check Mesh.exterior_series
#check Mesh.Staircase.band_near
#check Mesh.Staircase.weighted_drop
#check MeshOptimize.assignment
#check Mesh.Cells.cost
#check Mesh.combine_mass
#check Mesh.affineSlab_borel_all
#check Mesh.stable_cube_affine
#check Mesh.exists_stable_cube_level
#check MeshAssignment.minimize
#check Mesh.box_estimates
#check Mesh.exists_carry_step
#check Mesh.triangle
#check Mesh.successor_box
#check Mesh.slice_congruence
#check Subdivision.bound
#check QuotScheme.via_pieces
#check Branch.generic_inj
#check Sample.powers
#check Sample.interpolation
#check Sample.successor_bound
#check Sample.pieces
#check Branch.moments
#check Branch.sorted_eq
#check Branch.Sorting.generic
#check Branch.separate
#check Branch.padding
#check Branch.strings
#check Branch.bound
#check Generic.line
#check Generic.full
#check PowerProfile.correction
#check Branch.two_planes
#check PowerProfile.telescope
#check PowerProfile.hom_bound
#check Join.glue
#check Branch.plane_padded
#check Branch.plane_width
#check Branch.all_cross
#check Branch.one_plane
#check Join.Full.budget
#check Branch.exact_tail
#check Branch.smooth_flag
#check Branch.single
#check Branch.cross
#check Branch.terminal
#check Branch.extend
#check Branch.restricted_cross
#check Join.straighten
#check Join.Full.lift
#check Join.Full.parts
#check Join.Full.bound
#check Parameters.linear
#check Join.graph_bound
#check LinearIndex.quotient
#check Join.index_bound
#check Join.one_split
#check Box.any_field
#check Box.punctual_record
#check QuotScheme.box_iff
#check QuotScheme.via_band
#check Box.contains_tail
#check Echelon.Best.borel
#check Box.shear_kept
#check Box.jet_eq
#check Box.reduce
#check Box.tested
#check Box.grid_card
#check Box.bill_small
#check Box.upper_out
#check Box.outer_product
#check Box.sparse
#check Box.down
#check Box.convex
#check QuotScheme.moving
#check HilbertScheme.moving
#check Invariant.filtered_point
#check Invariant.subquotient
#check HilbertScheme.all_fields_lower
#check QuotScheme.upper_iff
#check QuotScheme.punctual_le
#check AffineRank.specialize
#check Plucker.specialize
#check QuotScheme.uniform_lower
#check HilbertScheme.uniform_lower
#check QuotScheme.dim_eq
#check QuotScheme.equal_iff
#check QuotScheme.fieldEquiv
#check HilbertScheme.fieldEquiv
#check QuotFunctor.represents
#check Change.natural
#check Coverage.covered_iff
#check Atlas.uniform_lower
#check Atlas.iff_chains
#check ChartRing.quotient_iff
#print axioms KrullChart.chain_iff
#print axioms QuotScheme.principalSupportTransition_trans
#print axioms PrimaryCertificate.lift_primary_jet_action
#print axioms QuotScheme.smooth_affine_generic_primary_rigidity
#print axioms HilbertScheme.presentedFieldIdeals
#print axioms HilbertScheme.smooth_presented_dimension_bounds
#print axioms QuotScheme.principalTransitionCutIso
#print axioms QuotScheme.relative_dimension_bounds_of_wholeSupport
#print axioms PrimaryCertificate.span_depthColumns_eq_intrinsic
#print axioms QuotScheme.FramedModel.principalQuotIso
#print axioms QuotScheme.principalSupportTransitionIso
#print axioms QuotScheme.principalSupportTransition_realize
#print axioms QuotScheme.principalSupportIsoOfPresentation
#print axioms wholeSupportOpen_pullback
#print axioms PrimaryCertificate.primary_matrix_on_basicOpen
#print axioms PrimaryCertificate.IsPrimary.range_eq_generalized
#print axioms QuotScheme.AmbientModel.commonOpens_eq_overlap
#print axioms QuotScheme.AmbientModel.principalAlgEquiv_trans
#print axioms QuotScheme.exists_framed_model
#print axioms QuotScheme.FramedModel.principalQuotChartMap
#print axioms QuotScheme.principalTransitionPoints_comp
#print axioms QuotScheme.principalSupportRealize_eq_iff_kernel
#print axioms QuotScheme.exists_localizedTransitionBasis
#print axioms AlgebraicSpread.finite_polynomial_quotientColumns
#print axioms QuotScheme.exists_supportOverlapOpen_iff
#print axioms QuotScheme.principalSupportCover
#print axioms QuotScheme.principalTransitionPoints_natural
#print axioms QuotScheme.QuotOverlapAtlas.dimension_bounds
#print axioms SmoothJets.smooth_affine_primary_rigidity
#print axioms SmoothJets.reframeQuotient_extend
#print axioms QuotScheme.principalSupportKernels_natural
#print axioms QuotScheme.rechart_presented_action
#print axioms smooth_projective_finite_support_sheaf_model
#print axioms exists_common_principal_finite
#print axioms SmoothJets.jetCoordinates_map_maximal
#print axioms SmoothJets.smooth_affine_point_rigidity
#print axioms smooth_projective_finite_support_model
#print axioms smooth_affine_bundle_model_at_support
#print axioms SmoothJets.kernelInBundleBasis_reframe
#print axioms QuotScheme.principalSupport_factor_iff
#print axioms QuotScheme.supportedKernel_natural
#print axioms immersion_proj_finite_points_affine
#print axioms SmoothJets.affine_support_exact_open
#print axioms QuotScheme.smooth_presented_dimension_bounds_nontrivial
#print axioms SmoothJets.exists_principal_bundle_frame_at_points
#print axioms QuotScheme.smooth_covered_dimension_bounds
#print axioms QuotScheme.smooth_presented_dimension_bounds
#print axioms QuotScheme.smooth_presented_upper
#print axioms Mesh.oneBlock_polynomial_asymptotic
#print axioms QuotScheme.standard_smooth_presented_dimension_bounds
#print axioms Mesh.oneBlock_obstructed_asymptotic
#print axioms SmoothJets.awayPointedJetEquiv_natural
#print axioms SmoothJets.smoothAffine_local_chart
#print axioms QuotScheme.standard_smooth_covered_upper
#print axioms QuotScheme.presentedBasisChart
#print axioms QuotScheme.standard_smooth_presented_upper
#print axioms QuotScheme.presentedRepresents
#print axioms QuotScheme.presentedTensorPoints_natural
#print axioms SmoothJets.presentedBaseChange_tmul
#print axioms Box.chart_profile_distance_by_layer
#print axioms QuotScheme.presentedFieldPoints
#print axioms QuotScheme.ClosedConditions.cutPresentation
#print axioms SmoothJets.affine_quotientSupportDescent
#print axioms SmoothJets.glueSupport_coefficient_span
#print axioms SmoothJets.pointedJetEquiv_natural
#print axioms MeshSupport.uniform_moving_primary_jet_family
#print axioms SplitSpecialization.primaryPositionJetAlgebraMap_injective
#print axioms SmoothJets.affine_support_exact
#print axioms MeshSupport.uniform_moving_primary_family
#print axioms Box.intrinsic_free_jets
#print axioms Box.defect_of_free_jet
#print axioms SmoothJets.smooth_dimension_bounds_from_support_charts
#print axioms SmoothJets.smooth_support_descends
#print axioms SmoothJets.Coordinates.fieldEquiv
#print axioms SmoothJets.standardSmooth_relativeJet
#print axioms SmoothJets.glueSupport_map_eq
#print axioms Box.blockTopQuotient_length
#print axioms Box.blockPadding_length
#print axioms MeshSupport.uniform_moving_rigidity
#print axioms Mesh.punctual_rigidity
#print axioms Mesh.uniform_punctual_integral_family
#print axioms Mesh.punctual_hilbert_fat_point
#print axioms Box.kernel_le_power_of_full_jet
#print axioms SmoothJets.smooth_punctual_atlas
#print axioms Box.jet_block_no_surjection
#print axioms SmoothJets.smooth_bundle_jet
#print axioms SmoothJets.freeQuotientKernelsEquiv
#print axioms Mesh.uniform_punctual_rigidity
#print axioms SmoothJets.smooth_stalk_jet
#print axioms SmoothJets.smooth_neighborhood_iso
#print axioms MeshSupport.chart_count_at_support_equiv
#print axioms Mesh.strict_central_estimate
#print axioms Mesh.strict_scalar_mesh
#print axioms Mesh.CentralReady.central_rigidity_area
#print axioms MeshRigidity.AlignedCubes.area_deficit
#print axioms Box.chartJetRank
#print axioms Box.chartTail_eq_power
#print axioms Mesh.chart_jet_defect_from_mesh
#print axioms QuotScheme.affine_dimension_bounds
#print axioms HilbertScheme.affine_dimension_bounds
#print axioms Mesh.affineLeadingDimension_eq
#print axioms Mesh.affineLeadingDimension_rank_one
#print axioms Mesh.central_estimate
#print axioms Mesh.scalar_mesh
#print axioms QuotScheme.affine_upper
#print axioms Mesh.CentralReady.central_instance
#print axioms Mesh.central_knobs
#print axioms MeshSupport.chart_concentration
#print axioms MeshSupport.chart_count_at_support
#print axioms Mesh.CentralReady.joint_positive_ready
#print axioms Mesh.central_to_scalar
#print axioms Mesh.uniform_upper
#print axioms Mesh.root_select
#print axioms Mesh.CentralReady.central_data
#print axioms Box.ground_jet_positions
#print axioms QuotScheme.charged_upper
#print axioms Mesh.small_plan
#print axioms Box.jet_defect_of_dimension
#print axioms Mesh.Staircase.positive_parent_center
#print axioms Mesh.exterior_boxes
#print axioms Mesh.sum_bad_grid_price_scaled
#print axioms MeshRigidity.rectangle_gap
#print axioms QuotScheme.upper_from_mesh
#print axioms MeshAssignment.branch_cost
#print axioms Mesh.exterior_series
#print axioms Mesh.Staircase.weighted_drop
#print axioms MeshOptimize.assignment
#print axioms Mesh.combine_mass
#print axioms Mesh.affineSlab_borel_all
#print axioms Mesh.stable_cube_affine
#print axioms MeshAssignment.minimize
#print axioms Mesh.box_estimates
#print axioms Mesh.exists_carry_step
#print axioms Mesh.triangle
#print axioms Mesh.slice_congruence
#print axioms QuotScheme.via_pieces
#print axioms Sample.interpolation
#print axioms Sample.pieces
#print axioms Branch.Sorting.generic
#print axioms Branch.bound
#print axioms Generic.full
#print axioms Branch.two_planes
#print axioms PowerProfile.hom_bound
#print axioms Join.glue
#print axioms Branch.plane_width
#print axioms Branch.all_cross
#print axioms Branch.one_plane
#print axioms Join.Full.budget
#print axioms Branch.single
#print axioms Branch.cross
#print axioms Branch.restricted_cross
#print axioms Join.straighten
#print axioms Join.Full.parts
#print axioms Join.Full.bound
#print axioms Parameters.linear
#print axioms Join.graph_bound
#print axioms LinearIndex.quotient
#print axioms Join.one_split
#print axioms Box.any_field
#print axioms Box.punctual_record
#print axioms QuotScheme.box_iff
#print axioms QuotScheme.via_band
#print axioms Box.contains_tail
#print axioms Echelon.Best.borel
#print axioms Box.shear_kept
#print axioms Box.jet_eq
#print axioms Box.reduce
#print axioms Box.tested
#print axioms Box.bill_small
#print axioms Box.upper_out
#print axioms Echelon.Best.ordered
#print axioms Echelon.Ordered.card_standard
#print axioms Band.Forced.kept
#print axioms Pins.Data.limit
#print axioms Pins.Data.reduce
#print axioms Echelon.complete
#print axioms Echelon.Ordered.sparse
#print axioms Box.down
#print axioms Box.convex
#print axioms Box.forced
#print axioms Box.eliminate
#print axioms Box.sparse
#print axioms Box.relation
#print axioms Box.compatible
#print axioms Box.limit
#print axioms Box.record
#print axioms Box.punctual
#print axioms Box.localize
#print axioms QuotScheme.moving
#print axioms HilbertScheme.moving
#print axioms Plucker.separates
#print axioms Plucker.defined_iff
#print axioms Plucker.cost_space
#print axioms Plucker.grassmann
#print axioms Invariant.subquotient
#print axioms Invariant.Bound.family
#print axioms Invariant.filtered_bound
#print axioms Invariant.filtered_point
#print axioms WordFiltration.generate
#print axioms WordFiltration.cutoff
#print axioms ChartRing.zero_iff
#print axioms ChartRing.geometric_iff
#print axioms ChartRing.quotient_iff
#print axioms Atlas.bound
#print axioms Atlas.inclusion
#print axioms Atlas.iff_chains
#print axioms Atlas.attained
#print axioms Atlas.uniform_lower
#print axioms ChartPoints.points
#print axioms PolyModule.power_le
#print axioms QuotFunctor.represents
#print axioms Coverage.covered_iff
#print axioms Border.presentation
#print axioms Change.natural
#print axioms Overlap.isUnit_iff
#print axioms OpenAtlas.glue_iff
#print axioms OpenAtlas.dim_glue
#print axioms QuotScheme.equal_iff
#print axioms QuotScheme.dim_eq
#print axioms QuotScheme.realize_eq
#print axioms QuotScheme.fieldEquiv
#print axioms HilbertScheme.fieldEquiv
#print axioms QuotScheme.uniform_lower
#print axioms HilbertScheme.uniform_lower
#print axioms AffineRank.normal
#print axioms AffineRank.detect
#print axioms AffineRank.specialize
#print axioms Parameters.basis
#print axioms ChartRank.detect
#print axioms Atlas.restriction
#print axioms QuotScheme.punctual_le
#print axioms QuotScheme.upper_iff
#print axioms QuotScheme.all_fields_lower
#print axioms AffineSheafQuotient.kernelEquiv
#print axioms AffineSheafQuotient.same_iff_kernel_eq
#print axioms AffineSheafQuotient.finite_annihilator_support
#print axioms Box.firstRelation_residue_rank
#print axioms Box.minimumBlockInitialSpace
#print axioms Box.firstRelation_jet_rank
#print axioms Box.firstRelation_obstruction_minimum
#print axioms Box.firstRelation_obstruction_attained
#print axioms PrimaryCertificate.free_of_independent_columns
#print axioms PrimaryCertificate.exists_primary_certificate
#print axioms PrimaryCertificate.span_wordScalars
#print axioms PrimaryCertificate.jet_words_span
#print axioms PrimaryCertificate.retainedColumns_map
#print axioms PrimaryCertificate.wordProduct_action
#print axioms PrimaryCertificate.primary_word_columns_on_basicOpen
#print axioms PrimaryCertificate.primary_words_with_generators_on_basicOpen
#print axioms PrimaryCertificate.IsPrimary.inherits_ambient_action
#print axioms PrimaryCertificate.IsPrimary.marked_ambient_point
#print axioms PrimaryCertificate.free_intrinsic_of_retained_columns
#print axioms PrimaryCertificate.retained_columns_of_free
#print axioms PrimaryCertificate.primary_free_intrinsic_on_basicOpen
#print axioms SmoothJets.smoothAffine_jet_finrank_eq
#print axioms SmoothJets.smoothAffine_jet_finite_of_point
#print axioms QuotScheme.principalSupportDet_refine
#print axioms QuotScheme.supportedKernel_refine_mem
#print axioms QuotScheme.supportedKernel_refine_span
#print axioms QuotScheme.supportOverlapOpen_basic
#print axioms QuotScheme.supportOverlapOpen_inf
#print axioms QuotScheme.principalSupportOpen_mul
#print axioms QuotScheme.exists_short_principal_word_basis
#print axioms QuotScheme.exists_presentedChart_principal
#print axioms PrimaryCertificate.smooth_primary_free_on_basicOpen
#print axioms PrimaryCertificate.exists_crt_primary_certificate
#print axioms QuotScheme.AmbientModel.principalAlgEquiv_refine
#print axioms QuotScheme.principalSupportTransition_refine_of_ambient
#print axioms QuotScheme.exists_presentedAffineTestMap
#print axioms QuotScheme.quotientActionKernel_baseChange
#print axioms QuotScheme.principalSheafQuotientAffinePoints
#print axioms QuotScheme.presentedSheafFieldPoints
#print axioms QuotScheme.exists_presentedTensorChartEquiv
#print axioms QuotScheme.presentedCoordinateMatrix_natural
#print axioms QuotScheme.AmbientModel.common_principal_mul
#print axioms QuotScheme.FramedModel.principalQuotIso_refine
#print axioms Box.extendedBlockRay_length
#print axioms Box.blockFirstLayer_finrank_eq_of_compatible
#print axioms Box.blockFirstLayer_free
#print axioms Box.retainedPlane_initial_minimum
#print axioms Box.retainedPlane_first_failure
#print axioms Box.retainedPlane_length
#print axioms Box.retainedPlane_kernel_injective
#print axioms Box.retainedPlane_parameter_family
#print axioms PrincipalKernelDescent.intersection_unique
#print axioms PrincipalKernelDescent.finite_projective_rank_of_principal_bases
#print axioms QuotScheme.exists_polynomialKernel_descent
#print axioms QuotScheme.exists_presentedAffineKernel
#print axioms Mesh.finiteDepth_obstructed_family
#print axioms QuotScheme.exists_presentedAffineQuotient
#print axioms QuotScheme.affinePresentedQuotientEquiv
#print axioms QuotScheme.affinePresentedQuotientEquiv_natural
#print axioms QuotScheme.presentedAffineSheafPoints
#print axioms QuotScheme.affineSheafFamily_finite_annihilator_support
#print axioms QuotScheme.presentedAffineSheafPoints_natural
#print axioms isoOfAffineTestEquiv_over
#print axioms Mesh.punctualChartClosure_dimension
#print axioms QuotScheme.presented_primary_family_of_generic_certificate
#print axioms PrimaryCertificate.polynomialSplit_eval
#print axioms PrimaryCertificate.depthQuotientEquiv_larger
#print axioms HilbertScheme.all_fields_lower
#print axioms Parameters.merge
#print axioms Cone.specialize
#print axioms Plucker.proportional
#print axioms Plucker.invariant
#print axioms Plucker.rank_recovery
#print axioms Plucker.specialize
