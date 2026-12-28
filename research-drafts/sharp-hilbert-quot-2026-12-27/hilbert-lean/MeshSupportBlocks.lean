import CoordinateChart
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# The geometric support decomposition of commuting operators

The nonzero joint generalized eigenspaces are the local summands. The
linear equivalence to their product intertwines the original operators
with nilpotent operators translated by the corresponding support.
-/

noncomputable section
open scoped DirectSum BigOperators
namespace HilbertQuarter.MeshSupport
open Module ChartPoints CoordinateChart
open scoped Classical

variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (T : I → Module.End F V)

def joint (p : I → F) : Submodule F V := ⨅ i, (T i).maxGenEigenspace (p i)

/-- Only nonzero summands count as support points. -/
abbrev Point := {p : I → F // joint T p ≠ ⊥}

abbrev block (p : Point T) := joint T p.val

variable (hc : ∀ i j, Commute (T i) (T j))
include hc

omit [FiniteDimensional F V] in
private theorem joint_indep : iSupIndep (joint T) :=
  Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
    (fun i j p => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) p)

theorem points_finite : Finite (Point T) :=
  (WellFoundedGT.finite_ne_bot_of_iSupIndep (joint_indep T hc)).to_subtype

@[instance_reducible] def pointType : Fintype (Point T) := by
  letI := points_finite T hc
  exact Fintype.ofFinite _

omit [FiniteDimensional F V] in
theorem block_maps (p : Point T) (i : I) :
    Set.MapsTo (T i) (block T p) (block T p) := by
  intro x hx
  rw [SetLike.mem_coe, show block T p = ⨅ j, (T j).maxGenEigenspace (p.val j) from rfl,
    Submodule.mem_iInf] at hx ⊢
  intro j
  exact Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) _ (hx j)

def restrictBlock (p : Point T) (i : I) : Module.End F (block T p) :=
  (T i).restrict (block_maps T hc p i)

def shift (p : Point T) (i : I) : Module.End F (block T p) :=
  restrictBlock T hc p i - p.val i • (1 : Module.End F (block T p))

omit [FiniteDimensional F V] in
theorem restrictBlock_add_scalar (p : Point T) (i : I) :
    restrictBlock T hc p i = shift T hc p i + p.val i • (1 : Module.End F (block T p)) :=
  (sub_add_cancel _ _).symm

omit [FiniteDimensional F V] in
theorem shift_commute (p : Point T) (i j : I) : Commute (shift T hc p i) (shift T hc p j) := by
  have he : Commute (restrictBlock T hc p i) (restrictBlock T hc p j) :=
    LinearMap.restrict_commute (hc i j) _ _
  unfold shift
  have scalar (a : F) (f : Module.End F (block T p)) : Commute (a • (1 : Module.End F (block T p))) f :=
    Algebra.commute_algebraMap_left a f
  exact (he.sub_right (scalar _ _).symm).sub_left ((scalar _ _).sub_right (scalar _ _))

theorem shift_nilpotent (p : Point T) (i : I) : IsNilpotent (shift T hc p i) := by
  let q := (T i).maxGenEigenspace (p.val i)
  have hle : block T p ≤ q := iInf_le _ i
  let A := T i - algebraMap F (Module.End F V) (p.val i)
  have hA : Set.MapsTo A (block T p) (block T p) :=
    fun x hx => (block T p).sub_mem (block_maps T hc p i hx) ((block T p).smul_mem _ hx)
  have he : A.restrict hA = shift T hc p i := by
    ext x
    rfl
  rw [← he]
  apply Module.End.isNilpotent_restrict_of_le hle
  exact (T i).isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (p.val i)

variable [IsAlgClosed F]

private theorem joint_top : iSup (joint T) = ⊤ :=
  Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    T (fun i j _ => hc i j) (fun i => (T i).iSup_maxGenEigenspace_eq_top)

private theorem block_internal : DirectSum.IsInternal (block T) :=
  DirectSum.isInternal_ne_bot_iff.mpr
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (joint_indep T hc) (joint_top T hc))

/-- An equivalence with the product of the nonzero local summands. -/
def split : V ≃ₗ[F] ((p : Point T) → block T p) := by
  let : Fintype (Point T) := pointType T hc
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap (block T)) (block_internal T hc)).symm.trans
    (DirectSum.linearEquivFunOnFintype F (Point T) (fun p => ↥(block T p)))

theorem split_symm_single (p : Point T) (x : block T p) :
    (split T hc).symm (Pi.single p x) = (x : V) := by
  simp only [split, LinearEquiv.symm_trans_apply, DirectSum.linearEquivFunOnFintype_symm_single]
  exact DirectSum.coeLinearMap_lof _ _ _

theorem split_symm_sum (x : (p : Point T) → block T p) :
    let : Fintype (Point T) := pointType T hc
    (split T hc).symm x = ∑ p : Point T, (x p : V) := by
  let : Fintype (Point T) := pointType T hc
  have he : (∑ p : Point T, Pi.single p (x p)) = x := by
    funext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Pi.single_eq_of_ne hq.symm]
    · simp
  calc
    _ = (split T hc).symm (∑ p : Point T, Pi.single p (x p)) := congrArg _ he.symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => split_symm_single T hc p (x p)

theorem split_intertwines (p : Point T) (i : I) (x : V) :
    split T hc (T i x) p = restrictBlock T hc p i (split T hc x p) := by
  let : Fintype (Point T) := pointType T hc
  let y := split T hc x
  let z (p : Point T) := restrictBlock T hc p i (y p)
  have hy : x = ∑ p : Point T, (y p : V) := by
    simpa [y] using split_symm_sum T hc y
  have he : T i x = (split T hc).symm z := by
    rw [hy, map_sum, split_symm_sum]
    rfl
  rw [he, LinearEquiv.apply_symm_apply]

omit hc [IsAlgClosed F] in
theorem length_positive (p : Point T) : 0 < finrank F (block T p) :=
  Nat.pos_of_ne_zero fun h => p.property (Submodule.finrank_eq_zero.mp h)

theorem lengths_sum :
    let : Fintype (Point T) := pointType T hc
    ∑ p : Point T, finrank F (block T p) = finrank F V := by
  let : Fintype (Point T) := pointType T hc
  change (∑ p : Point T, finrank F (block T p)) = finrank F V
  rw [← Module.finrank_pi_fintype]
  exact (split T hc).finrank_eq.symm

theorem points_card_le :
    let : Fintype (Point T) := pointType T hc
    Fintype.card (Point T) ≤ finrank F V := by
  let : Fintype (Point T) := pointType T hc
  rw [← lengths_sum T hc]
  calc
    _ = ∑ _ : Point T, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun p _ => length_positive T p

end HilbertQuarter.MeshSupport
