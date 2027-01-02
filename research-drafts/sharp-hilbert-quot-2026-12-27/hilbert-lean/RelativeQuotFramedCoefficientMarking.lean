import PresentedQuotAffineCoefficientMarking
import PresentedQuotRelativeClasses
import RelativeQuotFramedCoefficientGeometry
import RelativeQuotMarkedPullbackSquare

/-! # Marked ambient coefficient change from the chart frame -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineSheafQuotient AffineTest RelativeQuotRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e n : ℕ} {N : X.Modules}
    (A : FramedModel (q := q) N r e) (u : B →ₐ[K] C)

local notation "XB" => pullback (Spec.algebraMap K B) q
local notation "XC" => pullback (Spec.algebraMap K C) q
local notation "πB" => pullback.fst (Spec.algebraMap K B) q
local notation "πC" => pullback.fst (Spec.algebraMap K C) q
local notation "EB" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N
local notation "EC" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K C) q)) N
local notation "f" => framedCoefficientHom u A.J
local notation "g" => Spec.map f
local notation "i" => A.baseChangeAmbientMap B
local notation "j" => A.baseChangeAmbientMap C
local notation "t" => relativeCoeffAmbientMap q u
local notation "F" a => Scheme.Modules.pullback a
local notation "Res" a => Scheme.Modules.restrictFunctor a

/-- Given the transported frame on the coefficient square, the two actual
ambient chart families agree as marked quotients after pullback. -/
theorem affinePoint_markedPullback_of_frame
    (σ : EC ≅ (F t).obj EB) (z : (F t) ⋙ (Res j) ≅ (Res i) ⋙ (F g))
    (hframe : (Res j).mapIso σ ≪≫ z.app EB ≪≫
      (F g).mapIso (A.baseChangeAmbientTildeFrame B) ≪≫ freeTildePullback f e =
        A.baseChangeAmbientTildeFrame C)
    (x : AffinePresentedPoints (A := B) (e := e) (n := n) A.J)
    (P : MarkedRelativeQuotPresentation πB EB n) (Q : MarkedRelativeQuotPresentation πC EC n)
    (hP : (P.supportIdeal.support : Set ↥(XB : Scheme)) ⊆ (i).opensRange)
    (hQ : (Q.supportIdeal.support : Set ↥(XC : Scheme)) ⊆ (j).opensRange)
    (hPx : HasPresentedChartMark A.J i πB (A.baseChangeAmbientTildeFrame B) x P)
    (hQx : HasPresentedChartMark A.J j πC (A.baseChangeAmbientTildeFrame C)
      (changeAffinePresentedPoint A.J u x) Q) :
    ∃ k : (F t).obj P.target ≅ Q.target, (σ.hom ≫ (F t).map P.hom) ≫ k.hom = Q.hom := by
  obtain ⟨a, ha⟩ := hPx
  obtain ⟨a', ha'⟩ := hQx
  obtain ⟨d, hd⟩ := presentedAffineMarkedFamily_changeCoefficients A.J u x
  obtain ⟨k, hk⟩ := markedPullbackRestriction_of_chartSquare z σ P.hom Q.hom
    _ _ (A.baseChangeAmbientTildeFrame B) (A.baseChangeAmbientTildeFrame C)
    a a' (freeTildePullback f e) d ha ha' hd hframe
  have hrange : (j).opensRange = t ⁻¹ᵁ (i).opensRange := by
    simpa using IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (A.baseChangeAmbientMap_coefficient_isPullback q u) ⊤
  have hP' : t ⁻¹' (P.supportIdeal.support : Set ↥(XB : Scheme)) ⊆ (j).opensRange := by
    rw [hrange]
    exact Set.preimage_mono hP
  let _ : P.target.IsQuasicoherent := P.isRelativeFamily.quasiCoherent
  let _ : Q.target.IsQuasicoherent := Q.isRelativeFamily.quasiCoherent
  have hPzero := vanishesOn_compl_annihilatorSupport P.target P.isRelativeFamily.finiteSections
  have hQzero := vanishesOn_compl_annihilatorSupport Q.target Q.isRelativeFamily.finiteSections
  have hk' : (Res j).map ((F t).map P.hom) ≫ k.hom = (Res j).map (σ.inv ≫ Q.hom) := by
    apply (cancel_epi ((Res j).map σ.hom)).mp
    rw [← (Res j).map_comp_assoc, hk, ← (Res j).map_comp, Iso.hom_inv_id_assoc]
  obtain ⟨b, hb⟩ := markedPullback_same_of_restrict t j P.hom (σ.inv ≫ Q.hom)
    _ _ P.supportIdeal.support.isClosed Q.supportIdeal.support.isClosed
    hP' hQ hPzero hQzero k hk'
  exact ⟨b, by rw [Category.assoc, hb, Iso.hom_inv_id_assoc]⟩

end HilbertQuarter.QuotScheme.FramedModel
