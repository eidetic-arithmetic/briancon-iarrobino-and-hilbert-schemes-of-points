import AllFields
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
