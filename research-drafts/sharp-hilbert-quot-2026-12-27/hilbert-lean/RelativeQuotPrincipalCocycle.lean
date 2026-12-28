import RelativeQuotOverlapGluing
import QuotPrincipalTransitionComposition

/-! # Composition over a principal open common to three framed models -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (A B C : FramedModel (q := q) N r e)
    {g : Pol K A.a} {h : Pol K B.a} {k : Pol K C.a}
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h)
    (H' : B.toAmbientModel.principal h = C.toAmbientModel.principal k)

private abbrev backRing := CommRingCat.ofHom (B.overlapRingEquiv A H.symm).toRingHom

private theorem back_spec : Spec.map (backRing A B H) =
    (A.toAmbientModel.principalIso B.toAmbientModel H).hom := by
  change spec (B.overlapRingEquiv A H.symm).toRingHom = _
  rw [AmbientModel.principalAlgEquiv_spec]
  apply (cancel_mono (B.toAmbientModel.principalMap h)).mp
  rw [AmbientModel.principalIso_inv_fac,AmbientModel.principalIso_hom_fac]

private instance back_spec_open : IsOpenImmersion (Spec.map (backRing A B H)) :=
  (back_spec A B H).symm ▸ inferInstanceAs
    (IsOpenImmersion (A.toAmbientModel.principalIso B.toAmbientModel H).hom)

private theorem back_spec_fac : Spec.map (backRing A B H) ≫ B.toAmbientModel.principalMap h =
    A.toAmbientModel.principalMap g := by
  rw [back_spec,AmbientModel.principalIso_hom_fac]

private theorem otherFrame_pull_back :
    A.otherPrincipalFrame B H = pullTrivializationOn (Spec.map (backRing A B H))
      (B.toAmbientModel.principalMap h) (A.toAmbientModel.principalMap g)
      (back_spec_fac A B H).symm (B.principalFrame h) := by
  calc
    _ = pullTrivializationOn (A.toAmbientModel.principalIso B.toAmbientModel H).hom
        (B.toAmbientModel.principalMap h) (A.toAmbientModel.principalMap g)
        (A.toAmbientModel.principalIso_hom_fac B.toAmbientModel H).symm (B.principalFrame h) := by
      unfold FramedModel.otherPrincipalFrame pullTrivializationOn pullTrivialization restrictTrivialization
      rw [restrictFunctorCongr_eqToIso]
    _ = _ := pullTrivializationOn_congr (back_spec A B H).symm _ _ _ _ _

private theorem otherFrame_pull_comp :
    pullTrivializationOn (Spec.map (backRing A B H))
      (B.toAmbientModel.principalMap h) (A.toAmbientModel.principalMap g)
      (back_spec_fac A B H).symm (B.otherPrincipalFrame C H') =
      A.otherPrincipalFrame C (H.trans H') := by
  rw [otherFrame_pull_back B C H',pullTrivializationOn_comp,otherFrame_pull_back A C (H.trans H')]
  apply pullTrivializationOn_congr
  apply (cancel_mono (C.toAmbientModel.principalMap k)).mp
  rw [Category.assoc,back_spec_fac,back_spec_fac,back_spec_fac]

private theorem secondTransition_pull :
    mapFrame (B.overlapRingEquiv A H.symm).toAlgHom (B.principalFrameTransition C H') =
      sheafFrameTransition (A.otherPrincipalFrame B H) (A.otherPrincipalFrame C (H.trans H')) := by
  rw [otherFrame_pull_back A B H,← otherFrame_pull_comp A B C H H']
  simp only [pullTrivializationOn,pullTrivialization,← Iso.trans_assoc,sheafFrameTransition_precomp]
  exact sheafFrameTransition_restrict (backRing A B H) (B.principalFrame h) (B.otherPrincipalFrame C H')

private theorem mapFrame_comp_actual {S T W : Type} [CommRing S] [CommRing T] [CommRing W]
    [Algebra K S] [Algebra K T] [Algebra K W] (f : S →ₐ[K] T) (l : T →ₐ[K] W)
    (U : (Matrix (Fin e) (Fin e) S)ˣ) :
    mapFrame l (mapFrame f U) = mapFrame (l.comp f) U := by
  apply Units.ext
  ext i j
  rfl

private theorem mapFrame_mul_actual {S T : Type} [CommRing S] [CommRing T]
    [Algebra K S] [Algebra K T] (f : S →ₐ[K] T) (U V : (Matrix (Fin e) (Fin e) S)ˣ) :
    mapFrame f (U * V) = mapFrame f U * mapFrame f V := by
  unfold mapFrame
  exact map_mul (Units.map (f.toRingHom.mapMatrix.toMonoidHom :
    Matrix (Fin e) (Fin e) S →* Matrix (Fin e) (Fin e) T)) U V

/-- The matrices of the three actual bundle frames compose after transporting
coefficients to the third presentation of their common principal open. -/
theorem FramedModel.overlapMatrix_trans :
    mapFrame (B.overlapRingEquiv C H').toAlgHom (A.overlapMatrix B H) * B.overlapMatrix C H' =
      A.overlapMatrix C (H.trans H') := by
  let F := A.overlapRingEquiv B H
  let L := B.overlapRingEquiv C H'
  let E := A.overlapRingEquiv C (H.trans H')
  let P := B.overlapRingEquiv A H.symm
  let U := A.principalFrameTransition B H
  let V := B.principalFrameTransition C H'
  have hE : F.trans L = E := A.toAmbientModel.principalAlgEquiv_trans B.toAmbientModel C.toAmbientModel H H'
  have hL : P.trans E = L := B.toAmbientModel.principalAlgEquiv_trans A.toAmbientModel C.toAmbientModel
    H.symm (H.trans H')
  change mapFrame L.toAlgHom (mapFrame F.toAlgHom U) * mapFrame L.toAlgHom V =
    mapFrame E.toAlgHom (A.principalFrameTransition C (H.trans H'))
  calc
    _ = mapFrame E.toAlgHom U * mapFrame E.toAlgHom (mapFrame P.toAlgHom V) := by
      rw [mapFrame_comp_actual,mapFrame_comp_actual]
      change mapFrame (F.trans L).toAlgHom U * mapFrame L.toAlgHom V =
        mapFrame E.toAlgHom U * mapFrame (P.trans E).toAlgHom V
      rw [hE,hL]
    _ = mapFrame E.toAlgHom (U * mapFrame P.toAlgHom V) :=
      (mapFrame_mul_actual E.toAlgHom U (mapFrame P.toAlgHom V)).symm
    _ = _ := by
      apply congrArg (mapFrame E.toAlgHom)
      change sheafFrameTransition (A.principalFrame g) (A.otherPrincipalFrame B H) *
        mapFrame P.toAlgHom (B.principalFrameTransition C H') =
        sheafFrameTransition (A.principalFrame g) (A.otherPrincipalFrame C (H.trans H'))
      rw [secondTransition_pull A B C H H',sheafFrameTransition_trans]

/-- The principal-support isomorphisms of genuine framed models satisfy the
cocycle whenever a single principal neighborhood is common to all three. -/
theorem FramedModel.principalQuotIso_trans_actual (n : ℕ) :
    (A.principalQuotIso B H n).hom ≫ (B.principalQuotIso C H' n).hom =
      (A.principalQuotIso C (H.trans H') n).hom := by
  change principalSupportTransition (A.overlapRingEquiv B H) (A.overlapMatrix B H) ≫
      principalSupportTransition (B.overlapRingEquiv C H') (B.overlapMatrix C H') =
    principalSupportTransition (A.overlapRingEquiv C (H.trans H')) (A.overlapMatrix C (H.trans H'))
  rw [principalSupportTransition_trans, AmbientModel.principalAlgEquiv_trans,
    FramedModel.overlapMatrix_trans]

private theorem overlapIso_principal_ι (n : ℕ) :
    (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE (A.principalSupportOpen_le_overlap B n H) ≫
        (A.overlapIso B n).hom ≫ (B.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel).ι =
      (A.principalQuotIso B H n).hom ≫ (principalSupportOpen (e := e) (n := n) B.J h).ι := by
  let j := (B.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel).ι
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun v => v ≫ j) (A.overlapIso_hom_principal B n H)).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun v => (A.principalQuotIso B H n).hom ≫ v) (Scheme.homOfLE_ι _ _))))

/-- On a principal support patch common to all three models, the full
pair-overlap maps give the same map to the third glued Quot scheme. -/
theorem FramedModel.overlapIso_principal_trans_ι (n : ℕ) :
    (A.principalQuotIso B H n).hom ≫
        (B.toAmbientModel.scheme (e := e) (n := n)).homOfLE (B.principalSupportOpen_le_overlap C n H') ≫
        (B.overlapIso C n).hom ≫ (C.toAmbientModel.overlap B.toAmbientModel).ι =
      (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE
        (A.principalSupportOpen_le_overlap C n (H.trans H')) ≫
        (A.overlapIso C n).hom ≫ (C.toAmbientModel.overlap A.toAmbientModel).ι := by
  let j := (principalSupportOpen (e := e) (n := n) C.J k).ι
  exact (congrArg (fun v => (A.principalQuotIso B H n).hom ≫ v) (overlapIso_principal_ι B C H' n)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v ≫ j) (A.principalQuotIso_trans_actual B C H H' n)).trans
        (overlapIso_principal_ι A C (H.trans H') n).symm))

end HilbertQuarter.QuotScheme
