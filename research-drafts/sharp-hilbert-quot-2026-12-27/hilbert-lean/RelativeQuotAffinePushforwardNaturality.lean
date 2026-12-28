import RelativeQuotAffinePushforwardBaseChange

/-! # Naturality of affine pushforward base change on module maps -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace HilbertQuarter.RelativeQuotRestriction

variable (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C]

private abbrev rightMap : C →+* (B ⊗[A] C) :=
  (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom

/-- The linear comparison sends `((b ⊗ c) ⊗ m)` to `c ⊗ (b • m)`. -/
theorem affineTensorModuleBaseChange_hom_tmul (M : ModuleCat.{0} B)
    (b : B) (c : C) (m : M) :
    (affineTensorModuleBaseChange A B C M).hom
      ((b ⊗ₜ[A] c) ⊗ₜ[B, algebraMap B (B ⊗[A] C)] m) =
      c ⊗ₜ[A, algebraMap A C]
        (show (ModuleCat.restrictScalars (algebraMap A B)).obj M from b • m) :=
  rfl

/-- The linear comparison for the tensor-product square is natural in the
module and its module-linear maps. -/
def affineTensorModuleBaseChangeNatIso :
    ModuleCat.extendScalars (algebraMap B (B ⊗[A] C)) ⋙ ModuleCat.restrictScalars (rightMap A B C) ≅
      ModuleCat.restrictScalars (algebraMap A B) ⋙ ModuleCat.extendScalars (algebraMap A C) := by
  refine NatIso.ofComponents (affineTensorModuleBaseChange A B C) ?_
  intro M N u
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let F := ModuleCat.extendScalars (algebraMap B (B ⊗[A] C)) ⋙
    ModuleCat.restrictScalars (rightMap A B C)
  let G := ModuleCat.restrictScalars (algebraMap A B) ⋙ ModuleCat.extendScalars (algebraMap A C)
  change (affineTensorModuleBaseChange A B C N).hom (F.map u z) =
    G.map u ((affineTensorModuleBaseChange A B C M).hom z)
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, hx, hy]
  | tmul d m =>
    induction d using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul b c =>
      change (affineTensorModuleBaseChange A B C N).hom
          ((b ⊗ₜ[A] c) ⊗ₜ[B, algebraMap B (B ⊗[A] C)] u m) =
        c ⊗ₜ[A, algebraMap A C]
          (show (ModuleCat.restrictScalars (algebraMap A B)).obj N from u (b • m))
      rw [affineTensorModuleBaseChange_hom_tmul]
      exact congrArg (fun x : N => c ⊗ₜ[A, algebraMap A C]
        (show (ModuleCat.restrictScalars (algebraMap A B)).obj N from x))
          (u.hom.map_smul b m).symm

private def tildeRestrictScalarsNatIso {R S : CommRingCat.{0}} (f : R ⟶ S) :
    ModuleCat.restrictScalars f.hom ⋙ tilde.functor R ≅
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map f) := by
  refine NatIso.ofComponents (tildeRestrictScalarsIso f) ?_
  intro M N u
  let F := ModuleCat.restrictScalars f.hom
  let T := tilde.functor R
  let P := Scheme.Modules.pushforward (Spec.map f)
  let Δ := AffineSheaves.moduleSectionsPushforward f
  let η := tilde.toTildeΓNatIso (R := S)
  let ε := (tilde.adjunction (R := R)).counit
  let v := (tilde.functor S).map u
  have hη : u ≫ η.hom.app N = η.hom.app M ≫ (moduleSpecΓFunctor (R := S)).map v := by
    simpa only [Functor.id_map, Functor.comp_map, v] using η.hom.naturality u
  have hΔ : F.map ((moduleSpecΓFunctor (R := S)).map v) ≫ Δ.inv.app (tilde N) =
      Δ.inv.app (tilde M) ≫ (moduleSpecΓFunctor (R := R)).map (P.map v) :=
    Δ.inv.naturality v
  have hε : T.map ((moduleSpecΓFunctor (R := R)).map (P.map v)) ≫ ε.app (P.obj (tilde N)) =
      ε.app (P.obj (tilde M)) ≫ P.map v := ε.naturality (P.map v)
  have hs : F.map u ≫ F.map (η.hom.app N) ≫ Δ.inv.app (tilde N) =
      (F.map (η.hom.app M) ≫ Δ.inv.app (tilde M)) ≫
        (moduleSpecΓFunctor (R := R)).map (P.map v) := by
    rw [← F.map_comp_assoc, hη, F.map_comp, Category.assoc, hΔ, Category.assoc]
  change T.map (F.map u) ≫ T.map (F.map (η.hom.app N) ≫ Δ.inv.app (tilde N)) ≫
      ε.app (P.obj (tilde N)) =
    (T.map (F.map (η.hom.app M) ≫ Δ.inv.app (tilde M)) ≫ ε.app (P.obj (tilde M))) ≫ P.map v
  rw [← T.map_comp_assoc, hs, T.map_comp_assoc, hε, Category.assoc]

/-- Pushforward base change for affine module sheaves is natural in the
maps of modules. -/
def affineTildePushforwardBaseChangeNatIso :
    let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
    let g := Spec.map (CommRingCat.ofHom (algebraMap A C))
    let i := Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C)))
    let j := Spec.map (CommRingCat.ofHom (rightMap A B C))
    (tilde.functor (CommRingCat.of B) ⋙ Scheme.Modules.pushforward f) ⋙ Scheme.Modules.pullback g ≅
      (tilde.functor (CommRingCat.of B) ⋙ Scheme.Modules.pullback i) ⋙ Scheme.Modules.pushforward j := by
  let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let g : CommRingCat.of A ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap A C)
  let i : CommRingCat.of B ⟶ CommRingCat.of (B ⊗[A] C) :=
    CommRingCat.ofHom (algebraMap B (B ⊗[A] C))
  let j : CommRingCat.of C ⟶ CommRingCat.of (B ⊗[A] C) := CommRingCat.ofHom (rightMap A B C)
  let F := ModuleCat.restrictScalars f.hom
  let G := ModuleCat.extendScalars g.hom
  let I := ModuleCat.extendScalars i.hom
  let J := ModuleCat.restrictScalars j.hom
  let P := Scheme.Modules.pullback (Spec.map g)
  let Q := Scheme.Modules.pushforward (Spec.map j)
  let T := tilde.functor (CommRingCat.of C)
  calc
    _ ≅ (F ⋙ tilde.functor (CommRingCat.of A)) ⋙ P :=
      Functor.isoWhiskerRight (tildeRestrictScalarsNatIso f).symm P
    _ ≅ F ⋙ tilde.functor (CommRingCat.of A) ⋙ P := Functor.associator _ _ _
    _ ≅ F ⋙ G ⋙ T := Functor.isoWhiskerLeft F (AffineSheaves.tildePullback g)
    _ ≅ (F ⋙ G) ⋙ T := (Functor.associator _ _ _).symm
    _ ≅ (I ⋙ J) ⋙ T := Functor.isoWhiskerRight (affineTensorModuleBaseChangeNatIso A B C).symm T
    _ ≅ I ⋙ J ⋙ T := Functor.associator _ _ _
    _ ≅ I ⋙ tilde.functor (CommRingCat.of (B ⊗[A] C)) ⋙ Q :=
      Functor.isoWhiskerLeft I (tildeRestrictScalarsNatIso j)
    _ ≅ (I ⋙ tilde.functor (CommRingCat.of (B ⊗[A] C))) ⋙ Q := (Functor.associator _ _ _).symm
    _ ≅ _ := Functor.isoWhiskerRight (AffineSheaves.tildePullback i).symm Q

/-- The natural comparison has the previously defined affine base-change
isomorphisms as its components. -/
@[simp]
theorem affineTildePushforwardBaseChangeNatIso_hom_app (M : ModuleCat.{0} B) :
    (affineTildePushforwardBaseChangeNatIso A B C).hom.app M =
      (affineTildePushforwardBaseChange A B C M).hom := by
  simp [affineTildePushforwardBaseChangeNatIso, affineTildePushforwardBaseChange,
    affineTensorModuleBaseChangeNatIso, tildeRestrictScalarsNatIso]

end HilbertQuarter.RelativeQuotRestriction
