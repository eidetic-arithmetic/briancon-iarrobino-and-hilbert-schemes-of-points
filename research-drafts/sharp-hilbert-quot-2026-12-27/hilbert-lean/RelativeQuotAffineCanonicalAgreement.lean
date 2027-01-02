import RelativeQuotAffinePushforwardMate
import AffinePushforwardMateSections
import AffinePushforwardMateCancellation

/-! # Agreement of the affine pushforward comparison with the adjunction mate -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace HilbertQuarter.RelativeQuotRestriction

open AffineSheaves

set_option backward.isDefEq.respectTransparency false

variable (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]

local notation "RA" => CommRingCat.of A
local notation "RB" => CommRingCat.of B
local notation "RC" => CommRingCat.of C
local notation "RD" => CommRingCat.of (B ⊗[A] C)
local notation "f" => CommRingCat.ofHom (algebraMap A B)
local notation "g" => CommRingCat.ofHom (algebraMap A C)
local notation "i" => CommRingCat.ofHom (algebraMap B (B ⊗[A] C))
local notation "j" => CommRingCat.ofHom
  (AlgHom.toRingHom (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C))
local notation "GG" => Scheme.Modules.pullback (Spec.map g)
local notation "PJ" => Scheme.Modules.pushforward (Spec.map j)
local notation "GAdj" => Scheme.Modules.pullbackPushforwardAdjunction (Spec.map g)
local notation "IAdj" => Scheme.Modules.pullbackPushforwardAdjunction (Spec.map i)
local notation "TC" => tilde.functor RC
local notation "U₀" => ModuleCat.restrictScalars (algebraMap A B)
local notation "U₁" => ModuleCat.extendScalars (algebraMap B (B ⊗[A] C))
local notation "ϕ" => affineTensorModuleBaseChange A B C

private theorem explicit_comparison_conjugate (M : ModuleCat.{0} B) :
    (GG).map (tildeRestrictScalarsIso (f) M).hom ≫
      (affineTildePushforwardBaseChange A B C M).hom ≫
      (PJ).map ((tildePullback (i)).hom.app M) =
    (tildePullback (g)).hom.app ((U₀).obj M) ≫
      (TC).map (ϕ M).inv ≫
      (tildeRestrictScalarsIso (j) ((U₁).obj M)).hom := by
  let q := tildeRestrictScalarsIso (f) M
  let u := (tildePullback (i)).app M
  simp only [affineTildePushforwardBaseChange, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  change (GG).map q.hom ≫ (GG).map q.inv ≫
    (tildePullback (g)).hom.app ((U₀).obj M) ≫ (TC).map (ϕ M).inv ≫
    (tildeRestrictScalarsIso (j) ((U₁).obj M)).hom ≫ (PJ).map u.inv ≫ (PJ).map u.hom = _
  rw [← (GG).map_comp_assoc, Iso.hom_inv_id, (GG).map_id, Category.id_comp,
    ← (PJ).map_comp, Iso.inv_hom_id, (PJ).map_id, Category.comp_id]

private theorem affineTensorModuleBaseChange_inv_one (M : ModuleCat.{0} B)
    (m : (U₀).obj M) :
    (ϕ M).inv ((1 : C) ⊗ₜ[A, algebraMap A C] m) =
      ((1 : B) ⊗ₜ[A] (1 : C)) ⊗ₜ[B, algebraMap B (B ⊗[A] C)] (show M from m) := by
  apply (ConcreteCategory.bijective_of_isIso (ϕ M).hom).injective
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
  rw [affineTensorModuleBaseChange_hom_tmul, one_smul]
  rfl

/-- The explicit affine pushforward comparison is the canonical base-change mate. -/
theorem affinePushforwardCanonicalComparison_eq (M : ModuleCat.{0} B) :
    AffinePushforwardCanonicalComparisonGoal A B C M := by
  exact affinePushforwardMate_eq_of_conjugation (f) (g) (i) (j) (affineTensor_isPullback A B C).w
    M (affineTildePushforwardBaseChange A B C M).hom (ϕ M).inv
    (affineTensorModuleBaseChange_inv_one A B C M) (explicit_comparison_conjugate A B C M)

end HilbertQuarter.RelativeQuotRestriction
