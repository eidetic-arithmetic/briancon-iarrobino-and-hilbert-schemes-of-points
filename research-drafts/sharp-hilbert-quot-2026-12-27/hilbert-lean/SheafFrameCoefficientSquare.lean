import AffineMarkedRestrictionComparison
import SchemePullbackCompositionPath
import SheafFramePullbackCoherence

/-! # Canonical frames on a coefficient-change square -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets

open Scheme.Modules SheafOfModules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local notation "F" a => Scheme.Modules.pullback a
local notation "Res" a => Scheme.Modules.restrictFunctor a
local notation "Free[" U "," n "]" => SheafOfModules.free (R := Scheme.ringCatSheaf U) (Fin n)
local notation "freePull[" a "," n "]" =>
  pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom a) (Fin n)

/-- Identify the pullback from the ground scheme with the pullback
obtained in two steps through the first test scheme. -/
def pullbackSourceIso {V T X : Scheme.{0}} (t : V ⟶ T) (p : T ⟶ X) (q : V ⟶ X)
    (h : t ≫ p = q) (N : X.Modules) : (F q).obj N ≅ (F t).obj ((F p).obj N) :=
  (pullbackCongr h).symm.app N ≪≫ ((Scheme.Modules.pullbackComp t p).app N).symm

/-- Restriction to an open chart commutes with ambient pullback. -/
def restrictPullbackSquare {P Q V T : Scheme.{0}} (g : P ⟶ Q) (i : Q ⟶ T)
    (j : P ⟶ V) (t : V ⟶ T) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : g ≫ i = j ≫ t) : (F t) ⋙ (Res j) ≅ (Res i) ⋙ (F g) :=
  Functor.isoWhiskerLeft (F t) (restrictFunctorIsoPullback j) ≪≫
    Scheme.Modules.pullbackComp j t ≪≫ pullbackCongr h.symm ≪≫
    (Scheme.Modules.pullbackComp g i).symm ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoPullback i).symm (F g)

/-- A frame on the inverse image of the ground source in an ambient chart. -/
def chartFrameFromGround {P V U X : Scheme.{0}} (j : P ⟶ V) (q : V ⟶ X)
    (w : P ⟶ U) (a : U ⟶ X) [IsOpenImmersion j]
    (h : j ≫ q = w ≫ a) {N : X.Modules} {n : ℕ} (c : (F a).obj N ≅ Free[U, n]) :
    ((F q).obj N).restrict j ≅ Free[P, n] :=
  (restrictFunctorIsoPullback j).app ((F q).obj N) ≪≫
    (Scheme.Modules.pullbackComp j q).app N ≪≫ (pullbackCongr h).app N ≪≫
    ((Scheme.Modules.pullbackComp w a).app N).symm ≪≫
    (F w).mapIso c ≪≫ freePull[w, n]

@[reassoc] private theorem pullbackComp_hom_change_left {P T X : Scheme.{0}}
    {i j : P ⟶ T} (p : T ⟶ X) (h : i = j) (N : X.Modules) :
    (pullbackCongr h).hom.app ((F p).obj N) ≫ (Scheme.Modules.pullbackComp j p).hom.app N =
      (Scheme.Modules.pullbackComp i p).hom.app N ≫
        (pullbackCongr (congrArg (· ≫ p) h)).hom.app N := by
  subst j
  simp [pullbackCongr]

private theorem pullbackComp_paste_short {P Q T U X : Scheme.{0}}
    (g : P ⟶ Q) (i : Q ⟶ T) (p : T ⟶ X) (v : Q ⟶ U) (a : U ⟶ X)
    (w : P ⟶ U) (e₁ : i ≫ p = v ≫ a) (e₂ : g ≫ v = w)
    (e : (g ≫ i) ≫ p = w ≫ a) (N : X.Modules) :
    (Scheme.Modules.pullbackComp g i).inv.app ((F p).obj N) ≫
      (F g).map ((Scheme.Modules.pullbackComp i p).hom.app N) ≫
      (F g).map ((pullbackCongr e₁).hom.app N) ≫
      (F g).map ((Scheme.Modules.pullbackComp v a).inv.app N) ≫
      (Scheme.Modules.pullbackComp g v).hom.app ((F a).obj N) ≫
      (pullbackCongr e₂).hom.app ((F a).obj N) =
    (Scheme.Modules.pullbackComp (g ≫ i) p).hom.app N ≫
      (pullbackCongr e).hom.app N ≫ (Scheme.Modules.pullbackComp w a).inv.app N := by
  have h₀ : (Scheme.Modules.pullbackComp g i).inv.app ((F p).obj N) ≫
      (F g).map ((Scheme.Modules.pullbackComp i p).hom.app N) =
    (Scheme.Modules.pullbackComp (g ≫ i) p).hom.app N ≫
      (pullbackCongr (Category.assoc g i p)).hom.app N ≫
      (Scheme.Modules.pullbackComp g (i ≫ p)).inv.app N := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp g (i ≫ p)).hom.app N)).mp
    simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using
      pullbackComp_reassociate g i p N
  rw [reassoc_of% h₀, pullbackComp_inv_change_right_assoc,
    reassoc_of% (pullbackComp_reassociate_inv g v a N), pullbackComp_inv_change_left]
  rw [show (pullbackCongr (Category.assoc g v a)).inv.app N =
    (pullbackCongr (Category.assoc g v a).symm).hom.app N from rfl]
  simp only [pullbackCongr_trans_app_assoc]

private theorem square_prefix {P Q V T X : Scheme.{0}}
    (g : P ⟶ Q) (i : Q ⟶ T) (j : P ⟶ V) (t : V ⟶ T) (p : T ⟶ X)
    (h : g ≫ i = j ≫ t) (N : X.Modules) :
    (F j).map ((Scheme.Modules.pullbackComp t p).inv.app N) ≫
      (Scheme.Modules.pullbackComp j t).hom.app ((F p).obj N) ≫
      (pullbackCongr h.symm).hom.app ((F p).obj N) ≫
      (Scheme.Modules.pullbackComp (g ≫ i) p).hom.app N =
    (Scheme.Modules.pullbackComp j (t ≫ p)).hom.app N ≫
      (pullbackCongr ((Category.assoc j t p).symm.trans (congrArg (· ≫ p) h.symm))).hom.app N := by
  have h₀ := pullbackComp_reassociate_inv j t p N
  rw [show (pullbackCongr (Category.assoc j t p)).inv.app N =
    (pullbackCongr (Category.assoc j t p).symm).hom.app N from rfl] at h₀
  have h₁ : (F j).map ((Scheme.Modules.pullbackComp t p).inv.app N) ≫
      (Scheme.Modules.pullbackComp j t).hom.app ((F p).obj N) =
    (Scheme.Modules.pullbackComp j (t ≫ p)).hom.app N ≫
      (pullbackCongr (Category.assoc j t p).symm).hom.app N ≫
      (Scheme.Modules.pullbackComp (j ≫ t) p).inv.app N := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp j (t ≫ p)).inv.app N)).mp
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, Category.id_comp] using h₀
  rw [reassoc_of% h₁, pullbackComp_hom_change_left,
    Iso.inv_hom_id_app_assoc, pullbackCongr_trans_app]

/-- Pulling back a chart's free source frame along the coefficient square
uses the same marking as forming the second chart frame from the ground. -/
theorem chartFrameFromGround_coefficient {P Q V T U X : Scheme.{0}}
    (g : P ⟶ Q) (i : Q ⟶ T) (j : P ⟶ V) (t : V ⟶ T)
    (p : T ⟶ X) (q : V ⟶ X) (v : Q ⟶ U) (w : P ⟶ U) (a : U ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (h : g ≫ i = j ≫ t)
    (hp : t ≫ p = q) (hv : g ≫ v = w) (hi : i ≫ p = v ≫ a) (hj : j ≫ q = w ≫ a)
    {N : X.Modules} {n : ℕ} (c : (F a).obj N ≅ Free[U, n]) :
    (Res j).mapIso (pullbackSourceIso t p q hp N) ≪≫
      (restrictPullbackSquare g i j t h).app ((F p).obj N) ≪≫
      (F g).mapIso (chartFrameFromGround i p v a hi c) ≪≫ freePull[g, n] =
    chartFrameFromGround j q w a hj c := by
  subst q
  let M := (F p).obj N
  let s := restrictFunctorIsoPullback i
  let r := restrictFunctorIsoPullback j
  let k := (Scheme.Modules.pullbackComp t p).inv.app N
  let e : (g ≫ i) ≫ p = w ≫ a :=
    (Category.assoc g i p).trans ((congrArg (g ≫ ·) hi).trans
      ((Category.assoc g v a).symm.trans (congrArg (· ≫ a) hv)))
  have hgv : (F g).map (freePull[v, n]).hom ≫ (freePull[g, n]).hom =
      (Scheme.Modules.pullbackComp g v).hom.app (Free[U, n]) ≫ (freePull[(g ≫ v), n]).hom := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp g v).inv.app (Free[U, n]))).mp
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using pullbackFreeIso_comp g v (Fin n)
  have hfree : (freePull[(g ≫ v), n]).hom =
      (pullbackCongr hv).hom.app (Free[U, n]) ≫ (freePull[w, n]).hom := by
    subst w
    simp [pullbackCongr]
  apply Iso.ext
  unfold pullbackSourceIso restrictPullbackSquare chartFrameFromGround
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [show (pullbackCongr (rfl : t ≫ p = t ≫ p)).inv.app N = 𝟙 _ from rfl,
    (Res j).map_id, Category.id_comp]
  rw [reassoc_of% (r.hom.naturality k), ← (F g).map_comp_assoc (s.inv.app M) (s.hom.app M),
    s.inv_hom_id_app, (F g).map_id, Category.id_comp]
  rw [hgv, reassoc_of% ((Scheme.Modules.pullbackComp g v).hom.naturality c.hom), hfree,
    reassoc_of% ((pullbackCongr hv).hom.naturality c.hom)]
  rw [reassoc_of% (pullbackComp_paste_short g i p v a w hi hv e N),
    reassoc_of% (square_prefix g i j t p h N), pullbackCongr_trans_app_assoc]

end HilbertQuarter.SmoothJets
