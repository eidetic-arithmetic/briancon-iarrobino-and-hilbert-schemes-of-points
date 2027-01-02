import RelativeQuotFramedCoefficientFrame
import RelativeQuotFramedCoefficientMarking

/-! # Marked ambient chart families commute with coefficient change -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest RelativeQuotRestriction SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e n : ℕ} {N : X.Modules}
    (A : FramedModel (q := q) N r e) (u : B →ₐ[K] C)

local notation "XB" => pullback (Spec.algebraMap K B) q
local notation "XC" => pullback (Spec.algebraMap K C) q
local notation "πB" => pullback.fst (Spec.algebraMap K B) q
local notation "πC" => pullback.fst (Spec.algebraMap K C) q
local notation "pB" => pullback.snd (Spec.algebraMap K B) q
local notation "pC" => pullback.snd (Spec.algebraMap K C) q
local notation "EB" => Functor.obj (Scheme.Modules.pullback pB) N
local notation "EC" => Functor.obj (Scheme.Modules.pullback pC) N
local notation "g" => Spec.map (framedCoefficientHom u A.J)
local notation "i" => A.baseChangeAmbientMap B
local notation "j" => A.baseChangeAmbientMap C
local notation "t" => relativeCoeffAmbientMap q u
local notation "F" a => Scheme.Modules.pullback a

/-- Arbitrary change of affine coefficients pulls back the actual ambient
marked family assigned to a framed test to the family assigned to the changed test. -/
theorem affinePoint_markedPullback
    (x : AffinePresentedPoints (A := B) (e := e) (n := n) A.J)
    (P : MarkedRelativeQuotPresentation πB EB n) (Q : MarkedRelativeQuotPresentation πC EC n)
    (hP : (P.supportIdeal.support : Set ↥(XB : Scheme)) ⊆ (i).opensRange)
    (hQ : (Q.supportIdeal.support : Set ↥(XC : Scheme)) ⊆ (j).opensRange)
    (hPx : HasPresentedChartMark A.J i πB (A.baseChangeAmbientTildeFrame B) x P)
    (hQx : HasPresentedChartMark A.J j πC (A.baseChangeAmbientTildeFrame C)
      (changeAffinePresentedPoint A.J u x) Q) :
    let σ := pullbackSourceIso t pB pC (relativeCoeffAmbientMap_snd q u) N
    ∃ k : (F t).obj P.target ≅ Q.target, (σ.hom ≫ (F t).map P.hom) ≫ k.hom = Q.hom := by
  intro σ
  let z := restrictPullbackSquare g i j t (A.baseChangeAmbientMap_coefficient q u)
  exact A.affinePoint_markedPullback_of_frame u σ z (A.baseChangeAmbientTildeFrame_coefficient u)
    x P Q hP hQ hPx hQx

private theorem markedRestrictionOfComparison {D C : Type*} [Category D] [Category C]
    {H G : D ⥤ C} (z : G ≅ H) {E M : D} {E' N : C}
    (σ : E' ≅ H.obj E) (p : E ⟶ M) (q : E' ⟶ N)
    (h : ∃ a : H.obj M ≅ N, (σ.hom ≫ H.map p) ≫ a.hom = q) :
    ∃ k : G.obj M ≅ N, ((σ ≪≫ (z.app E).symm).hom ≫ G.map p) ≫ k.hom = q := by
  obtain ⟨a, ha⟩ := h
  refine ⟨z.app M ≪≫ a, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [reassoc_of% (z.hom.naturality p), z.inv_hom_id_app_assoc]
  simpa only [Category.assoc] using ha

set_option maxHeartbeats 900000 in
/-- Over an open immersion on the affine base, the coefficient-changed
marked family is the restriction of the original marked family. -/
theorem affinePoint_markedRestriction
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom u.toRingHom))]
    (x : AffinePresentedPoints (A := B) (e := e) (n := n) A.J)
    (P : MarkedRelativeQuotPresentation πB EB n) (Q : MarkedRelativeQuotPresentation πC EC n)
    (hP : (P.supportIdeal.support : Set ↥(XB : Scheme)) ⊆ (i).opensRange)
    (hQ : (Q.supportIdeal.support : Set ↥(XC : Scheme)) ⊆ (j).opensRange)
    (hPx : HasPresentedChartMark A.J i πB (A.baseChangeAmbientTildeFrame B) x P)
    (hQx : HasPresentedChartMark A.J j πC (A.baseChangeAmbientTildeFrame C)
      (changeAffinePresentedPoint A.J u x) Q) :
    let σ := pullbackSourceIso t pB pC (relativeCoeffAmbientMap_snd q u) N
    let z := Scheme.Modules.restrictFunctorIsoPullback t
    let b := σ ≪≫ (z.app EB).symm
    ∃ k : P.target.restrict t ≅ Q.target,
      (b.hom ≫ (Scheme.Modules.restrictFunctor t).map P.hom) ≫ k.hom = Q.hom := by
  intro σ z b
  exact markedRestrictionOfComparison z σ P.hom Q.hom
    (A.affinePoint_markedPullback u x P Q hP hQ hPx hQx)

end HilbertQuarter.QuotScheme.FramedModel
