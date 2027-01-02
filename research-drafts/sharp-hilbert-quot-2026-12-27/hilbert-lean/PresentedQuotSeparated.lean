import PresentedQuotAffineInjectiveTest
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Uniqueness in the valuative criterion for the presented Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HilbertQuarter.QuotScheme

open AffineTest PolyModule

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {m e n : ℕ} (J : Ideal (Pol K m))

local notation "D" => presentedConditions (e := e) (n := n) J

/-- Two extensions of a marked quotient from the fraction field of a
valuation ring agree, by injectivity of change of coefficients. -/
theorem presentedCut_valuativeCriterion_uniqueness :
    ValuativeCriterion.Uniqueness (D).cutBase := by
  intro S
  obtain ⟨c, hc⟩ := Spec.map_surjective S.i₂
  let : Algebra K S.R := c.hom.toAlgebra
  let : Algebra K S.K := ((algebraMap S.R S.K).comp c.hom).toAlgebra
  let : IsScalarTower K S.R S.K := IsScalarTower.of_algebraMap_eq' rfl
  let j := IsScalarTower.toAlgHom K S.R S.K
  refine ⟨fun a b => CommSq.LiftStruct.ext ?_⟩
  let p : AffinePresentedPoints (A := S.R) (e := e) (n := n) J :=
    ⟨a.l, a.fac_right.trans hc.symm⟩
  let q : AffinePresentedPoints (A := S.R) (e := e) (n := n) J :=
    ⟨b.l, b.fac_right.trans hc.symm⟩
  have h : changeAffinePresentedPoint J j p = changeAffinePresentedPoint J j q :=
    Subtype.ext (a.fac_left.trans b.fac_left.symm)
  exact congrArg Subtype.val (changeAffinePresentedPoint_injective j
    (IsFractionRing.injective S.R S.K) J h)

private theorem cutScheme_quasiSeparatedSpace (C : ClosedConditions K m e n) :
    QuasiSeparatedSpace C.cutScheme := by
  let G := C.cutAtlas.glue
  refine Scheme.quasiSeparatedSpace_of_isOpenCover
    (fun i => (C.cutPatch i).opensRange) ?_ (fun i => isAffineOpen_opensRange _) ?_
  · refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨i, y, rfl⟩ := G.ι_jointly_surjective z
    exact Opens.mem_iSup.mpr ⟨i, ⟨y, rfl⟩⟩
  · intro i j
    simp only [Scheme.Hom.coe_opensRange]
    rw [← IsOpenImmersion.range_pullback_to_base_of_left (C.cutPatch i) (C.cutPatch j)]
    let I : C.cutOverlap i j ≅ pullback (C.cutPatch i) (C.cutPatch j) :=
      (G.vPullbackConeIsLimit i j).conePointUniqueUpToIso (limit.isLimit _)
    have hI : I.hom ≫ pullback.fst (C.cutPatch i) (C.cutPatch j) = C.cutInc i j :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left
    rw [← (Scheme.Hom.surjective I.hom).range_comp]
    change IsCompact (Set.range (I.hom ≫ pullback.fst (C.cutPatch i) (C.cutPatch j) ≫ C.cutPatch i))
    rw [← Category.assoc, hI]
    have hC : CompactSpace (C.cutOverlap i j : Scheme) :=
      inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Localization.Away (C.cutDet i j)))))
    exact isCompact_range (C.cutInc i j ≫ C.cutPatch i).continuous

/-- The structure map of the finite presented Quot atlas is separated. -/
theorem presentedCut_isSeparated : IsSeparated (D).cutBase := by
  let := cutScheme_quasiSeparatedSpace D
  let : QuasiSeparated (D).cutBase :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiSeparated) (f := (D).cutBase)).mpr inferInstance
  exact IsSeparated.of_valuativeCriterion _ (presentedCut_valuativeCriterion_uniqueness J)

end HilbertQuarter.QuotScheme
