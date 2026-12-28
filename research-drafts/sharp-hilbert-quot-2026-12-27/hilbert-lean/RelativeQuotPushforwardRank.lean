import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! # Constant rank of a pushforward checked on the test base -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

private def restrictRingHom {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    X.ringCatSheaf ⟶
      (j.opensFunctor.sheafPushforwardContinuous RingCat _ _).obj Y.ringCatSheaf :=
  let α : X.presheaf ⟶ j.opensFunctor.op ⋙ Y.presheaf := { app U := (j.appIso U.unop).inv }
  ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩

private theorem appLE_congr {X T : Scheme.{u}} {f g : X ⟶ T} (h : f = g)
    (U : T.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

/-- Pushforward commutes with restriction to any open of the target. -/
def restrictPushforward {X T : Scheme.{u}} (f : X ⟶ T) (U : T.Opens) :
    Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor U.ι ≅
      Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward (f ∣_ U) := by
  let j := (f ⁻¹ᵁ U).ι
  let F := U.ι.opensFunctor
  let G := Opens.map f.base
  let V := Opens.map (f ∣_ U).base
  let W := j.opensFunctor
  let α : V ⋙ W ≅ F ⋙ G :=
    NatIso.ofComponents (fun o => eqToIso (image_morphismRestrict_preimage f U o))
      (fun _ => Subsingleton.elim _ _)
  letI : Functor.IsContinuous (F ⋙ G) (Opens.grothendieckTopology U) (Opens.grothendieckTopology X) :=
    Functor.isContinuous_comp F G _ (Opens.grothendieckTopology T) _
  letI : Functor.IsContinuous (V ⋙ W) (Opens.grothendieckTopology U) (Opens.grothendieckTopology X) :=
    Functor.isContinuous_comp V W _ (Opens.grothendieckTopology (f ⁻¹ᵁ U)) _
  refine SheafOfModules.pushforwardComp (restrictRingHom U.ι) f.toRingCatSheafHom ≪≫
    SheafOfModules.pushforwardCongr₂ _ α ?_ ≪≫
    (SheafOfModules.pushforwardComp (f ∣_ U).toRingCatSheafHom (restrictRingHom j)).symm
  ext o : 3
  let C := U.ι ''ᵁ o.unop
  let D := (f ∣_ U) ⁻¹ᵁ o.unop
  have hD : j ''ᵁ D = f ⁻¹ᵁ C := image_morphismRestrict_preimage f U o.unop
  change (forget₂ CommRingCat RingCat).map
    ((U.ι.appIso o.unop).inv ≫ f.appLE C (j ''ᵁ D) hD.le) =
      (forget₂ CommRingCat RingCat).map ((f ∣_ U).app o.unop ≫ (j.appIso D).inv)
  apply congrArg ((forget₂ CommRingCat RingCat).map)
  apply (cancel_epi (U.ι.appIso o.unop).hom).mp
  apply (cancel_mono (j.appIso D).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [U.ι.appIso_hom', j.appIso_hom', (f ∣_ U).app_eq_appLE,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr (morphismRestrict_ι f U).symm C D _ _

/-- A sheaf has finite locally free rank `n` when each point has an open
neighborhood where the sheaf is free on `Fin n`. -/
def HasLocallyFreeRank {T : Scheme.{u}} (M : T.Modules) (n : ℕ) : Prop :=
  ∀ x : T, ∃ U : T.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ SheafOfModules.free (ULift.{u} (Fin n)))

private def restrictFreeIso {S T : Scheme.{u}} (j : S ⟶ T) [IsOpenImmersion j]
    (I : Type u) : Scheme.Modules.restrict (SheafOfModules.free (R := T.ringCatSheaf) I) j ≅
      SheafOfModules.free I := by
  let F := Scheme.Modules.restrictFunctor j
  let _ : Limits.PreservesColimitsOfShape (Discrete I) F :=
    inferInstanceAs (Limits.PreservesColimitsOfShape (Discrete I) (Scheme.Modules.restrictFunctor j))
  exact (SheafOfModules.mapFreeIso F I (Scheme.Modules.restrictUnitIso j).symm).symm

/-- A trivialization on an open immersion gives a trivialization on its
image open. -/
def freeOnOpensRange {S T : Scheme.{u}} (j : S ⟶ T) [IsOpenImmersion j]
    (M : T.Modules) (I : Type u) (e : M.restrict j ≅ SheafOfModules.free I) :
    M.restrict j.opensRange.ι ≅ SheafOfModules.free I := by
  let U := j.opensRange
  let a := IsOpenImmersion.isoOfRangeEq j U.ι (by rw [← Scheme.Hom.coe_opensRange, U.range_ι])
  have h : a.inv ≫ j = U.ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  exact (Scheme.Modules.restrictFunctorCongr h.symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp a.inv j).app M ≪≫
    (Scheme.Modules.restrictFunctor a.inv).mapIso e ≪≫ restrictFreeIso a.inv I

/-- Locally free rank descends from its restrictions on a base-open cover. -/
theorem hasLocallyFreeRank_of_cover {T : Scheme.{u}} {I : Type u} (U : I → T.Opens)
    (hcover : IsOpenCover U) (M : T.Modules) (n : ℕ)
    (h : ∀ i, HasLocallyFreeRank (M.restrict (U i).ι) n) :
    HasLocallyFreeRank M n := by
  intro x
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  obtain ⟨W, hW, ⟨e⟩⟩ := h i ⟨x, hi⟩
  let j := W.ι ≫ (U i).ι
  let b := (Scheme.Modules.restrictFunctorComp W.ι (U i).ι).app M ≪≫ e
  exact ⟨j.opensRange, ⟨⟨⟨x, hi⟩, hW⟩, rfl⟩, ⟨freeOnOpensRange j M _ b⟩⟩

/-- A locally free pushforward of constant rank on each open of a
test-base cover gives a locally free global pushforward of that rank. -/
theorem pushforward_hasLocallyFreeRank_of_localRank {X T : Scheme.{u}} (f : X ⟶ T)
    {I : Type u} (U : I → T.Opens) (hcover : IsOpenCover U) (M : X.Modules)
    (N : ∀ i, (f ⁻¹ᵁ U i : X.Opens).toScheme.Modules) (n : ℕ)
    (hM : ∀ i, Nonempty (M.restrict (f ⁻¹ᵁ U i).ι ≅ N i))
    (hrank : ∀ i, HasLocallyFreeRank ((Scheme.Modules.pushforward (f ∣_ U i)).obj (N i)) n) :
    HasLocallyFreeRank ((Scheme.Modules.pushforward f).obj M) n := by
  apply hasLocallyFreeRank_of_cover U hcover
  intro i x
  obtain ⟨e⟩ := hM i
  obtain ⟨W, hW, ⟨b⟩⟩ := hrank i x
  let a := (restrictPushforward f (U i)).app M ≪≫ (Scheme.Modules.pushforward (f ∣_ U i)).mapIso e
  exact ⟨W, hW, ⟨(Scheme.Modules.restrictFunctor W.ι).mapIso a ≪≫ b⟩⟩

/-- An open cover of the test scheme on which the pushforwards are free
of rank `n` proves the constant-rank condition on the global pushforward. -/
theorem pushforward_hasLocallyFreeRank_of_cover {X T : Scheme.{u}} (f : X ⟶ T)
    {I : Type u} (U : I → T.Opens) (hcover : IsOpenCover U) (M : X.Modules)
    (N : ∀ i, (f ⁻¹ᵁ U i : X.Opens).toScheme.Modules) (n : ℕ)
    (hM : ∀ i, Nonempty (M.restrict (f ⁻¹ᵁ U i).ι ≅ N i))
    (hrank : ∀ i, Nonempty ((Scheme.Modules.pushforward (f ∣_ U i)).obj (N i) ≅
      SheafOfModules.free (ULift.{u} (Fin n)))) :
    HasLocallyFreeRank ((Scheme.Modules.pushforward f).obj M) n := by
  intro x
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  obtain ⟨e⟩ := hM i
  obtain ⟨b⟩ := hrank i
  exact ⟨U i, hi, ⟨(restrictPushforward f (U i)).app M ≪≫
    (Scheme.Modules.pushforward (f ∣_ U i)).mapIso e ≪≫ b⟩⟩

end HilbertQuarter.RelativeQuotRestriction
