import RelativeQuotRefinement
import AffineSheafFrameRestriction

/-! # Refinement of the actual sheaf frames on principal overlaps -/
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (A B : FramedModel (q := q) N r e)
    {g g' : Pol K A.a} {h h' : Pol K B.a}

private def refinementMap (D : AmbientModel q r) {s s' : Pol K D.a}
    (H : PrimeSpectrum.basicOpen (D.denominator s') ≤ PrimeSpectrum.basicOpen (D.denominator s)) :
    basic (D.denominator s') ⟶ basic (D.denominator s) :=
  spec (principalAmbientRefine D.J H).toRingHom

private theorem refinementMap_fac (D : AmbientModel q r) {s s' : Pol K D.a}
    (H : PrimeSpectrum.basicOpen (D.denominator s') ≤ PrimeSpectrum.basicOpen (D.denominator s)) :
    refinementMap D H ≫ D.principalMap s = D.principalMap s' := D.refine_spec_fac H

private instance refinementMap_open (D : AmbientModel q r) {s s' : Pol K D.a}
    (H : PrimeSpectrum.basicOpen (D.denominator s') ≤ PrimeSpectrum.basicOpen (D.denominator s)) :
    IsOpenImmersion (refinementMap D H) := by
  let _ : IsOpenImmersion (refinementMap D H ≫ D.principalMap s) :=
    (refinementMap_fac D H).symm ▸ inferInstanceAs (IsOpenImmersion (D.principalMap s'))
  exact IsOpenImmersion.of_comp _ (D.principalMap s)

private theorem refinementMap_inclusion (D : AmbientModel q r) {s s' : Pol K D.a}
    (H : PrimeSpectrum.basicOpen (D.denominator s') ≤ PrimeSpectrum.basicOpen (D.denominator s)) :
    inclusion (D.denominator s') = refinementMap D H ≫ inclusion (D.denominator s) := by
  apply (cancel_mono D.map).mp
  rw [Category.assoc]
  exact (refinementMap_fac D H).symm

private theorem principalFrame_pull (s : Pol K A.a) :
    A.principalFrame s = pullTrivializationOn (inclusion (A.toAmbientModel.denominator s))
      A.map (A.toAmbientModel.principalMap s) rfl A.frame := by
  change A.principalFrame s = pullTrivializationOn _ _ (_ ≫ _) rfl A.frame
  rw [pullTrivializationOn_rfl]
  rfl

private theorem otherPrincipalFrame_pull
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h) :
    A.otherPrincipalFrame B H = pullTrivializationOn (A.toAmbientModel.principalIso B.toAmbientModel H).hom
      (B.toAmbientModel.principalMap h) (A.toAmbientModel.principalMap g)
      (A.toAmbientModel.principalIso_hom_fac B.toAmbientModel H).symm (B.principalFrame h) := by
  unfold FramedModel.otherPrincipalFrame pullTrivializationOn pullTrivialization restrictTrivialization
  rw [restrictFunctorCongr_eqToIso]

private theorem principalFrame_refinement
    (HA : PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g') ≤
      PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g)) :
    A.principalFrame g' = pullTrivializationOn (refinementMap A.toAmbientModel HA)
      (A.toAmbientModel.principalMap g) (A.toAmbientModel.principalMap g')
      (refinementMap_fac A.toAmbientModel HA).symm (A.principalFrame g) := by
  rw [principalFrame_pull A g, pullTrivializationOn_comp, principalFrame_pull A g']
  apply pullTrivializationOn_congr
  exact refinementMap_inclusion A.toAmbientModel HA

private theorem otherPrincipalFrame_refinement
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h)
    (H' : A.toAmbientModel.principal g' = B.toAmbientModel.principal h')
    (HA : PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g') ≤
      PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g))
    (HB : PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h') ≤
      PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h)) :
    A.otherPrincipalFrame B H' = pullTrivializationOn (refinementMap A.toAmbientModel HA)
      (A.toAmbientModel.principalMap g) (A.toAmbientModel.principalMap g')
      (refinementMap_fac A.toAmbientModel HA).symm (A.otherPrincipalFrame B H) := by
  rw [otherPrincipalFrame_pull A B H, pullTrivializationOn_comp,
    otherPrincipalFrame_pull A B H', principalFrame_refinement B HB, pullTrivializationOn_comp]
  apply pullTrivializationOn_congr
  apply (cancel_mono (B.toAmbientModel.principalMap h)).mp
  rw [Category.assoc, Category.assoc, refinementMap_fac, AmbientModel.principalIso_hom_fac,
    AmbientModel.principalIso_hom_fac, refinementMap_fac]

private theorem principalFrameTransition_refinement
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h)
    (H' : A.toAmbientModel.principal g' = B.toAmbientModel.principal h')
    (HA : PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g') ≤
      PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g))
    (HB : PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h') ≤
      PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h)) :
    mapFrame (principalAmbientRefine A.J HA) (A.principalFrameTransition B H) =
      A.principalFrameTransition B H' := by
  unfold FramedModel.principalFrameTransition
  rw [principalFrame_refinement A HA, otherPrincipalFrame_refinement A B H H' HA HB]
  simp only [pullTrivializationOn, pullTrivialization, ← Iso.trans_assoc, sheafFrameTransition_precomp]
  let _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (principalAmbientRefine A.J HA).toRingHom)) :=
    refinementMap_open A.toAmbientModel HA
  exact sheafFrameTransition_restrict (CommRingCat.ofHom (principalAmbientRefine A.J HA).toRingHom)
    (A.principalFrame g) (A.otherPrincipalFrame B H)

/-- The matrices of actual bundle frames agree under restriction to any smaller
principal neighborhood represented in both affine charts. -/
theorem FramedModel.overlapMatrix_refine
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h)
    (H' : A.toAmbientModel.principal g' = B.toAmbientModel.principal h')
    (HA : PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g') ≤
      PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g))
    (HB : PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h') ≤
      PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h)) :
    mapFrame (principalAmbientRefine B.J HB) (A.overlapMatrix B H) = A.overlapMatrix B H' := by
  apply Units.ext
  ext i j
  change principalAmbientRefine B.J HB (A.overlapRingEquiv B H ((A.principalFrameTransition B H).val i j)) =
    A.overlapRingEquiv B H' ((A.principalFrameTransition B H').val i j)
  rw [A.toAmbientModel.principalAlgEquiv_refine B.toAmbientModel H H' HA HB]
  exact congrArg (A.overlapRingEquiv B H')
    (congrArg (fun (U : (Matrix (Fin e) (Fin e) (PrincipalAmbient A.J g'))ˣ) => U.val i j)
      (principalFrameTransition_refinement A B H H' HA HB))

/-- The scheme isomorphisms of the actual framed principal support opens commute
with their inclusions after arbitrary common principal refinement. -/
theorem FramedModel.principalQuotIso_refine_actual {n : ℕ}
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h)
    (H' : A.toAmbientModel.principal g' = B.toAmbientModel.principal h')
    (HA : PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g') ≤
      PrimeSpectrum.basicOpen (A.toAmbientModel.denominator g))
    (HB : PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h') ≤
      PrimeSpectrum.basicOpen (B.toAmbientModel.denominator h)) :
    (presentedConditions A.J).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) A.J HA) ≫
        (A.principalQuotIso B H n).hom =
      (A.principalQuotIso B H' n).hom ≫
        (presentedConditions B.J).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) B.J HB) :=
  A.principalQuotIso_refine B H H' HA HB (A.overlapMatrix_refine B H H' HA HB)

end HilbertQuarter.QuotScheme
