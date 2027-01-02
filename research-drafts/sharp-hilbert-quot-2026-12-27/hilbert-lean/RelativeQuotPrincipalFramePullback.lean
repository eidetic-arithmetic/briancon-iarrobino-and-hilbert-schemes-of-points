import AffineFreeFramePullback
import RelativeQuotPrincipalFrameComparisonGoal
import SchemePullbackFramePath
import SheafRestrictionPullbackFramePaths

/-! # The canonical principal marking is pulled back from its original frame -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineSheafQuotient AffineTest PolyModule SmoothJets
open Scheme.Modules SheafOfModules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048
set_option maxHeartbeats 900000

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e : ℕ} {N : X.Modules}
    (U : FramedModel (q := q) N r e)

local notation "F" a => Scheme.Modules.pullback a
local notation "freePull[" a "," n "]" =>
  pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom a) (Fin n)
local notation "π" => pullback.snd (Spec.algebraMap K B) q

private theorem mapIso_assoc_replace {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D) {W X Y Y' : C} {Z Z' : D}
    (r : W ≅ X) (b : X ≅ Y) (p : Y' ≅ Y) (s : G.obj Y' ≅ Z) (u : Z ≅ Z')
    (t : G.obj Y ≅ Z') (h : G.mapIso p.symm ≪≫ s ≪≫ u = t) :
    G.mapIso (r ≪≫ b ≪≫ p.symm) ≪≫ s ≪≫ u = G.mapIso (r ≪≫ b) ≪≫ t := by
  rw [← Iso.trans_assoc r, Functor.mapIso_trans, Iso.trans_assoc, h]

private theorem iso_reassoc_replace_tail {C : Type*} [Category C] {A B C' D E G : C}
    (a : A ≅ B) (b : B ≅ C') (c : C' ≅ D) (d : D ≅ E) (e : E ≅ G) (u : C' ≅ G)
    (h : c ≪≫ d ≪≫ e = u) : (a ≪≫ b ≪≫ c ≪≫ d) ≪≫ e = a ≪≫ b ≪≫ u := by
  simp only [Iso.trans_assoc, h]

private theorem baseChangePrincipalMap_right (g : Pol K U.a) :
    Spec.map (affineSheafLocalizationHom (A := B) U.J g) ≫ U.baseChangeAmbientRight B =
      spec (principalAmbientGroundMap (A := B) U.J g).toRingHom ≫
        inclusion (U.toAmbientModel.denominator g) := by
  apply (cancel_mono U.map).mp
  have h := U.baseChangePrincipalMap_comp_snd (A := B) g
  rw [baseChangePrincipalMap, Category.assoc, baseChangeAmbientMap_comp_snd,
    AmbientModel.principalMap] at h
  simpa only [Category.assoc] using h

private theorem principalFrame_as_pullback (g : Pol K U.a) :
    ((restrictFunctorIsoPullback (U.toAmbientModel.principalMap g)).app N).symm ≪≫
        U.principalFrame g =
      ((pullbackComp (inclusion (U.toAmbientModel.denominator g)) U.map).app N).symm ≪≫
        (F (inclusion (U.toAmbientModel.denominator g))).mapIso
          (((restrictFunctorIsoPullback U.map).app N).symm ≪≫ U.frame) ≪≫
        freePull[inclusion (U.toAmbientModel.denominator g), e] := by
  exact pullTrivialization_as_pullback (inclusion (U.toAmbientModel.denominator g)) U.map U.frame

private theorem baseChangePrincipalFrame_sequential (g : Pol K U.a) :
    let k := U.baseChangePrincipalMap (A := B) g
    let i := Spec.map (affineSheafLocalizationHom (A := B) U.J g)
    let j := U.baseChangeAmbientMap B
    let v := U.baseChangeAmbientRight B
    let E := (F π).obj N
    U.baseChangePrincipalTildeFrame (B := B) g ≪≫ piTildeFrame (LocalizedTest U.J g B) e =
      (restrictFunctorIsoPullback k).app E ≪≫ ((pullbackComp i j).app E).symm ≪≫
      (F i).mapIso ((pullbackComp j π).app N ≪≫
        (pullbackCongr (U.baseChangeAmbientMap_comp_snd B)).app N ≪≫
        ((pullbackComp v U.map).app N).symm ≪≫
        (F v).mapIso (((restrictFunctorIsoPullback U.map).app N).symm ≪≫ U.frame) ≪≫
        freePull[v, e]) ≪≫ freePull[i, e] := by
  intro k i j v E
  let f := affineSheafLocalizationHom (A := B) U.J g
  let a := U.map
  let c := ((restrictFunctorIsoPullback a).app N).symm ≪≫ U.frame
  let p := piTildeFrame (B ⊗[K] (Pol K U.a ⧸ U.J)) e
  let p' := piTildeFrame (LocalizedTest U.J g B) e
  let r := (restrictFunctorIsoPullback j).app E
  have hA : U.baseChangeAmbientTildeFrame B = U.baseChangeAmbientFrame B ≪≫ p.symm := by
    as_aux_lemma =>
      unfold baseChangeAmbientTildeFrame p piTildeFrame
      simp only [Iso.trans_symm]
      rfl
  have hI : (F i).mapIso p.symm ≪≫ freeTildePullback f e ≪≫ p' = freePull[i, e] := by
    as_aux_lemma =>
      rw [show freeTildePullback f e ≪≫ p' = pullbackTrivialization f p from
        freeTildePullback_eq_pullbackTrivialization f e]
      unfold pullbackTrivialization
      rw [← Iso.trans_assoc, ← Functor.mapIso_trans, Iso.symm_self_id, Functor.mapIso_refl, Iso.refl_trans]
  have hJ : r.symm ≪≫ U.baseChangeAmbientFrame B =
      (pullbackComp j π).app N ≪≫ (pullbackCongr (U.baseChangeAmbientMap_comp_snd B)).app N ≪≫
      ((pullbackComp v a).app N).symm ≪≫ (F v).mapIso c ≪≫ freePull[v, e] := by
    as_aux_lemma =>
      change r.symm ≪≫ r ≪≫ (pullbackComp j π).app N ≪≫
        (pullbackCongr (U.baseChangeAmbientMap_comp_snd B)).app N ≪≫
        ((pullbackComp v a).app N).symm ≪≫ (F v).mapIso c ≪≫ freePull[v, e] = _
      exact Iso.symm_self_id_assoc r _
  have hM : (F i).mapIso (r.symm ≪≫ U.baseChangeAmbientTildeFrame B) ≪≫
      freeTildePullback f e ≪≫ p' =
    (F i).mapIso (r.symm ≪≫ U.baseChangeAmbientFrame B) ≪≫ freePull[i, e] := by
    as_aux_lemma =>
      have hM₀ := mapIso_assoc_replace (F i) r.symm (U.baseChangeAmbientFrame B) p
        (freeTildePullback f e) p' (freePull[i, e]) hI
      exact (congrArg (fun z : E.restrict j ≅ tilde (ModuleCat.of
        (CommRingCat.of (B ⊗[K] (Pol K U.a ⧸ U.J))) (Fin e → B ⊗[K] (Pol K U.a ⧸ U.J))) =>
        (F i).mapIso (r.symm ≪≫ z) ≪≫ freeTildePullback f e ≪≫ p') hA).trans hM₀
  have hT : U.baseChangePrincipalTildeFrame (B := B) g ≪≫ p' =
      (restrictFunctorIsoPullback k).app E ≪≫ ((pullbackComp i j).app E).symm ≪≫
      (F i).mapIso (r.symm ≪≫ U.baseChangeAmbientFrame B) ≪≫ freePull[i, e] := by
    as_aux_lemma =>
      change (((restrictFunctorIsoPullback k).app E ≪≫ ((pullbackComp i j).app E).symm ≪≫
        (F i).mapIso (r.symm ≪≫ U.baseChangeAmbientTildeFrame B) ≪≫ freeTildePullback f e) ≪≫ p') = _
      exact iso_reassoc_replace_tail ((restrictFunctorIsoPullback k).app E)
        ((pullbackComp i j).app E).symm ((F i).mapIso (r.symm ≪≫ U.baseChangeAmbientTildeFrame B))
        (freeTildePullback f e) p' _ hM
  exact hT.trans (congrArg
    (fun z => (restrictFunctorIsoPullback k).app E ≪≫ ((pullbackComp i j).app E).symm ≪≫
      (F i).mapIso z ≪≫ freePull[i, e]) hJ)

/-- In free sheaf coordinates, the marked principal test family uses
the pullback of the original principal frame along the actual affine
coefficient morphism. -/
theorem baseChangePrincipalFrame_as_ground_pullback
    (hFree : ∀ {X₁ Y₁ Z₁ : Scheme.{0}} (i : X₁ ⟶ Y₁) (j : Y₁ ⟶ Z₁),
      (pullbackComp i j).inv.app (SheafOfModules.free (R := Z₁.ringCatSheaf) (Fin e)) ≫
        (F i).map (freePull[j, e]).hom ≫ (freePull[i, e]).hom = (freePull[(i ≫ j), e]).hom)
    (g : Pol K U.a) :
    let ground := spec (principalAmbientGroundMap (A := B) U.J g).toRingHom
    let j₀ := U.toAmbientModel.principalMap g
    let k := U.baseChangePrincipalMap (A := B) g
    let E := (F π).obj N
    U.baseChangePrincipalTildeFrame (B := B) g ≪≫ piTildeFrame (LocalizedTest U.J g B) e =
      (restrictFunctorIsoPullback k).app E ≪≫ (pullbackComp k π).app N ≪≫
        (pullbackCongr (U.baseChangePrincipalMap_comp_snd (A := B) g)).app N ≪≫
        ((pullbackComp ground j₀).app N).symm ≪≫
        (F ground).mapIso (((restrictFunctorIsoPullback j₀).app N).symm ≪≫ U.principalFrame g) ≪≫
        freePull[ground, e] := by
  intro ground j₀ k E
  let f := affineSheafLocalizationHom (A := B) U.J g
  let i := Spec.map f
  let j := U.baseChangeAmbientMap B
  let v := U.baseChangeAmbientRight B
  let d := inclusion (U.toAmbientModel.denominator g)
  let a := U.map
  let c := ((restrictFunctorIsoPullback a).app N).symm ≪≫ U.frame
  have hL := pullbackFrame_paste i j π v a ground d (U.baseChangeAmbientMap_comp_snd B)
    (U.baseChangePrincipalMap_right (B := B) g)
    (U.baseChangePrincipalMap_comp_snd (A := B) g) c.hom (hFree i v) (hFree ground d)
  let r := (restrictFunctorIsoPullback k).app E
  let J := (pullbackComp k π).app N
  let D := (pullbackCongr (U.baseChangePrincipalMap_comp_snd (A := B) g)).app N
  let O := ((pullbackComp ground j₀).app N).symm
  let b := ((restrictFunctorIsoPullback j₀).app N).symm ≪≫ U.principalFrame g
  let b' := ((pullbackComp d a).app N).symm ≪≫ (F d).mapIso c ≪≫ freePull[d, e]
  have hb : b = b' := principalFrame_as_pullback U g
  refine (baseChangePrincipalFrame_sequential (B := B) U g).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => r ≪≫ J ≪≫ D ≪≫ O ≪≫ (F ground).mapIso z ≪≫
    freePull[ground, e]) hb.symm)
  apply Iso.ext
  simpa only [r, J, D, O, k, j₀, baseChangePrincipalMap, AmbientModel.principalMap,
    c, b', Iso.trans_hom, Iso.app_hom, Iso.app_inv, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc] using
    (congrArg (fun z => r.hom ≫ z) hL)

end HilbertQuarter.QuotScheme.FramedModel
