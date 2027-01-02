import SchemePullbackFramePath
import SheafRestrictionPullbackFramePaths
import RelativeQuotOriginalPrincipalFrames
import RelativeQuotPrincipalMatrixComparison

/-! # Transport of the two original frames to the common affine test -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineSheafQuotient AffineTest PolyModule SmoothJets
open Scheme.Modules SheafOfModules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048
set_option maxHeartbeats 600000

local notation "F" a => Scheme.Modules.pullback a
local notation "Free[" X "," n "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) (Fin n)
local notation "freePull[" a "," n "]" =>
  pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom a) (Fin n)

@[reassoc] private theorem pullbackComp_hom_change_left {X Y Z : Scheme.{0}}
    {i j : X ⟶ Y} (k : Y ⟶ Z) (h : i = j) (M : Z.Modules) :
    (pullbackCongr h).hom.app ((F k).obj M) ≫ (pullbackComp j k).hom.app M =
      (pullbackComp i k).hom.app M ≫ (pullbackCongr (congrArg (· ≫ k) h)).hom.app M := by
  subst j
  simp [pullbackCongr]

private theorem pullTrivializationOn_as_pullback {P Q X : Scheme.{0}}
    (d : P ⟶ Q) (a : Q ⟶ X) (b : P ⟶ X) [IsOpenImmersion d] [IsOpenImmersion a]
    [IsOpenImmersion b] (h : b = d ≫ a) {M : X.Modules} {n : ℕ}
    (c : M.restrict a ≅ Free[Q, n]) :
    ((restrictFunctorIsoPullback b).app M).symm ≪≫ pullTrivializationOn d a b h c =
      (pullbackCongr h).app M ≪≫ ((pullbackComp d a).app M).symm ≪≫
        (F d).mapIso (((restrictFunctorIsoPullback a).app M).symm ≪≫ c) ≪≫
        freePull[d, n] := by
  subst b
  rw [pullTrivializationOn_rfl]
  change _ = Iso.refl ((F (d ≫ a)).obj M) ≪≫ _
  rw [Iso.refl_trans]
  exact pullTrivialization_as_pullback d a c

/-- A principal frame written as pullback of a ground frame. -/
def groundRestrictionFrame {P T Q X : Scheme.{0}}
    (j : P ⟶ T) (π : T ⟶ X) (v : P ⟶ Q) (a : Q ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion a] (h : j ≫ π = v ≫ a)
    {M : X.Modules} {n : ℕ} (b : M.restrict a ≅ Free[Q, n]) :
    ((F π).obj M).restrict j ≅ Free[P, n] :=
  (restrictFunctorIsoPullback j).app ((F π).obj M) ≪≫ (pullbackComp j π).app M ≪≫
    (pullbackCongr h).app M ≪≫ ((pullbackComp v a).app M).symm ≪≫
    (F v).mapIso (((restrictFunctorIsoPullback a).app M).symm ≪≫ b) ≪≫ freePull[v, n]

/-- The two ground presentations of a pulled-back frame agree after
transport along their commutative square. -/
private theorem groundRestrictionFrame_transport {P Q T R S X : Scheme.{0}}
    (i : P ⟶ Q) (j : Q ⟶ T) (k : P ⟶ T) (π : T ⟶ X)
    (v : Q ⟶ R) (a : R ⟶ X) (w : P ⟶ S) (b : S ⟶ X) (d : S ⟶ R)
    [IsOpenImmersion j] [IsOpenImmersion k] [IsOpenImmersion a] [IsOpenImmersion b]
    [IsOpenImmersion d] (h : i ≫ j = k) (e₁ : j ≫ π = v ≫ a)
    (e₂ : i ≫ v = w ≫ d) (e₃ : k ≫ π = w ≫ b) (e₄ : b = d ≫ a)
    {n : ℕ} {M : X.Modules} (c : M.restrict a ≅ Free[R, n])
    (hiv : (pullbackComp i v).inv.app (Free[R, n]) ≫ (F i).map (freePull[v, n]).hom ≫
      (freePull[i, n]).hom = (freePull[(i ≫ v), n]).hom)
    (hwd : (pullbackComp w d).inv.app (Free[R, n]) ≫ (F w).map (freePull[d, n]).hom ≫
      (freePull[w, n]).hom = (freePull[(w ≫ d), n]).hom) :
    (restrictFunctorIsoPullbackComp i j k h).app ((F π).obj M) ≪≫
      (F i).mapIso (groundRestrictionFrame j π v a e₁ c) ≪≫ freePull[i, n] =
    groundRestrictionFrame k π w b e₃ (pullTrivializationOn d a b e₄ c) := by
  let Y := (F π).obj M
  let r := restrictFunctorIsoPullback j
  let a₀ := ((restrictFunctorIsoPullback a).app M).symm ≪≫ c
  let e₀ : (i ≫ j) ≫ π = w ≫ (d ≫ a) :=
    (congrArg (· ≫ π) h).trans (e₃.trans (congrArg (w ≫ ·) e₄))
  have hpaste := pullbackFrame_paste i j π v a w d e₁ e₂ e₀ a₀.hom hiv hwd
  apply Iso.ext
  unfold restrictFunctorIsoPullbackComp groundRestrictionFrame
  rw [pullTrivializationOn_as_pullback d a b e₄ c]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  rw [← (F i).map_comp_assoc (r.inv.app Y) (r.hom.app Y), r.inv_hom_id_app,
    (F i).map_id ((F j).obj Y), Category.id_comp]
  rw [← (F i).map_comp_assoc ((F v).map ((restrictFunctorIsoPullback a).inv.app M))
    ((F v).map c.hom), ← (F v).map_comp]
  change _ ≫ _ ≫
      ((pullbackComp i j).inv.app Y ≫
        (F i).map ((pullbackComp j π).hom.app M) ≫
        (F i).map ((pullbackCongr e₁).hom.app M) ≫
        (F i).map ((pullbackComp v a).inv.app M) ≫
        (F i).map ((F v).map a₀.hom) ≫ (F i).map (freePull[v, n]).hom ≫ (freePull[i, n]).hom) =
    _
  rw [hpaste, pullbackComp_hom_change_left_assoc π h.symm,
    pullbackCongr_trans_app_assoc (congrArg (· ≫ π) h.symm) e₀]
  rw [← pullbackCongr_trans_app_assoc e₃ (congrArg (w ≫ ·) e₄),
    ← pullbackComp_inv_change_right_assoc w e₄]
  simp only [a₀, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.map_comp,
    Category.assoc]

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e : ℕ} {N : X.Modules}
    (U V : FramedModel (q := q) N r e)
    {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)

/-- If the principal frames are the pullbacks of the indicated ground
frames, free-pullback composition gives the actual frame comparison. -/
theorem principalOverlapFrameGoal_of_groundFrames
    (hFree : ∀ {X₁ Y₁ Z₁ : Scheme.{0}} (i : X₁ ⟶ Y₁) (j : Y₁ ⟶ Z₁),
      (pullbackComp i j).inv.app (Free[Z₁, e]) ≫
        (F i).map (freePull[j, e]).hom ≫ (freePull[i, e]).hom = (freePull[(i ≫ j), e]).hom)
    (hGround : ∀ (W : FramedModel (q := q) N r e) (g' : Pol K W.a),
      W.baseChangePrincipalTildeFrame (B := B) g' ≪≫ piTildeFrame (LocalizedTest W.J g' B) e =
        groundRestrictionFrame (W.baseChangePrincipalMap (A := B) g')
          (pullback.snd (Spec.algebraMap K B) q)
          (spec (principalAmbientGroundMap (A := B) W.J g').toRingHom)
          (W.toAmbientModel.principalMap g') (W.baseChangePrincipalMap_comp_snd (A := B) g')
          (W.principalFrame g')) :
    U.PrincipalOverlapFrameGoal (B := B) V H := by
  let f₀ := U.toAmbientModel.principalAlgEquiv V.toAmbientModel H
  let T := principalAmbientTransition (A := B) f₀
  let f := CommRingCat.ofHom T.toRingHom
  let i := Spec.map f
  let j := U.baseChangePrincipalMap (A := B) g
  let k := V.baseChangePrincipalMap (A := B) h
  let π := pullback.snd (Spec.algebraMap K B) q
  let E := (F π).obj N
  let v := spec (principalAmbientGroundMap (A := B) U.J g).toRingHom
  let a := U.toAmbientModel.principalMap g
  let w₀ := CommRingCat.ofHom (principalAmbientGroundMap (A := B) V.J h).toRingHom
  let w := Spec.map w₀
  let b := V.toAmbientModel.principalMap h
  let d := (U.toAmbientModel.principalIso V.toAmbientModel H).inv
  let e₁ : j ≫ π = v ≫ a := U.baseChangePrincipalMap_comp_snd (A := B) g
  let e₃ : k ≫ π = w ≫ b := V.baseChangePrincipalMap_comp_snd (A := B) h
  let e₄ : b = d ≫ a := (U.toAmbientModel.principalIso_inv_fac V.toAmbientModel H).symm
  let hjk : i ≫ j = k := U.baseChangePrincipalMap_transition (A := B) V H
  have e₂ : i ≫ v = w ≫ d := by
    apply (cancel_mono a).mp
    calc
      _ = i ≫ j ≫ π := by rw [Category.assoc, ← e₁]
      _ = k ≫ π := by rw [← Category.assoc, hjk]
      _ = w ≫ b := e₃
      _ = _ := by rw [Category.assoc, ← e₄]
  let c := pullTrivializationOn d a b e₄ (U.principalFrame g)
  let p := piTildeFrame (LocalizedTest U.J g B) e
  let p' := piTildeFrame (LocalizedTest V.J h B) e
  let u := U.baseChangePrincipalTildeFrame (B := B) g
  let z := V.baseChangePrincipalTildeFrame (B := B) h
  let s := (restrictFunctorIsoPullbackComp i j k hjk).app E
  have hu : u ≪≫ p = groundRestrictionFrame j π v a e₁ (U.principalFrame g) :=
    hGround U g
  have hz : z ≪≫ p' = groundRestrictionFrame k π w b e₃ (V.principalFrame h) :=
    hGround V h
  have hfree : freeTildePullback f e ≪≫ p' = (F i).mapIso p ≪≫ freePull[i, e] :=
    freeTildePullback_eq_pullbackTrivialization f e
  have hu' : (s ≪≫ (F i).mapIso u ≪≫ freeTildePullback f e) ≪≫ p' =
      groundRestrictionFrame k π w b e₃ c := by
    rw [Iso.trans_assoc, Iso.trans_assoc, hfree,
      ← Iso.trans_assoc ((F i).mapIso u), ← Functor.mapIso_trans, hu]
    exact groundRestrictionFrame_transport i j k π v a w b d hjk e₁ e₂ e₃ e₄
      (U.principalFrame g) (hFree i v) (hFree w d)
  let A := (restrictFunctorIsoPullback k).app E ≪≫ (pullbackComp k π).app N ≪≫
    (pullbackCongr e₃).app N ≪≫ ((pullbackComp w b).app N).symm ≪≫
    (F w).mapIso (((restrictFunctorIsoPullback b).app N).symm)
  have hA (c' : N.restrict b ≅ Free[_, e]) :
      groundRestrictionFrame k π w b e₃ c' = A ≪≫ pullbackTrivialization w₀ c' := by
    simp only [A, groundRestrictionFrame, pullbackTrivialization, Functor.mapIso_trans,
      Iso.trans_assoc, E, w]
  apply U.principalOverlapFrameGoal_of_sheafFrameTransition (B := B) V H
  change sheafFrameTransition ((s ≪≫ (F i).mapIso u ≪≫ freeTildePullback f e) ≪≫ p') (z ≪≫ p') =
    HilbertQuarter.QuotScheme.principalFrameTransition (A := B)
      (mapFrame f₀.toAlgHom (U.principalFrameTransition V H))
  rw [hu', hz, hA, hA, sheafFrameTransition_precomp, ← sheafFrameTransition_pullback w₀,
    show sheafFrameTransition c (V.principalFrame h) =
      mapFrame f₀.toAlgHom (U.principalFrameTransition V H) from U.principalFrameTransition_on_other V H]
  exact principalAmbientGroundMap_matrix (A := B) V.J h _

end HilbertQuarter.QuotScheme.FramedModel
