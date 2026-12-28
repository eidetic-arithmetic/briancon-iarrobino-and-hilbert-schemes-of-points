import AllFields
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

open HilbertQuarter

#check QuotScheme.all_fields_lower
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
#print axioms HilbertScheme.all_fields_lower
#print axioms Parameters.merge
#print axioms Cone.specialize
#print axioms Plucker.proportional
#print axioms Plucker.invariant
#print axioms Plucker.rank_recovery
#print axioms Plucker.specialize
