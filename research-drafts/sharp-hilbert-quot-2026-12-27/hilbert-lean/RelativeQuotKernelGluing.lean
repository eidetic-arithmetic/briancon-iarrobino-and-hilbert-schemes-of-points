import RelativeQuotRestriction
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! # Gluing compatible marked sheaf kernels across open covers -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 200000

namespace HilbertQuarter.RelativeQuotRestriction

universe u v w

variable {X : Scheme.{u}}

private def sectionsFunctor (V : X.Opens) : X.Modules ⥤ Ab :=
  Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (Opposite.op V)

private instance sectionsFunctor_preservesLimitsOfShape {J : Type v} [Category.{w} J]
    [HasLimitsOfShape J Ab.{u}] [PreservesLimitsOfShape J (Scheme.Modules.toPresheaf X)]
    (V : X.Opens) : PreservesLimitsOfShape J (sectionsFunctor V) := by
  let G := (evaluation (Opens X)ᵒᵖ Ab.{u}).obj (Opposite.op V)
  have : PreservesLimitsOfShape J G :=
    evaluation_preservesLimitsOfShape (J := J) (Opposite.op V)
  exact comp_preservesLimitsOfShape (Scheme.Modules.toPresheaf X) G

private instance sectionsFunctor_preservesZero (V : X.Opens) :
    (sectionsFunctor V).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

private theorem exists_kernel_section_iff {E N : X.Modules} (f : E ⟶ N)
    (V : X.Opens) (s : Γ(E,V)) :
    (∃ t : Γ(kernel f,V), (kernel.ι f).app V t = s) ↔ f.app V s = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact congrArg (fun p : kernel f ⟶ N => p.app V t) (kernel.condition f)
  · intro h
    let G := sectionsFunctor V
    let e := PreservesKernel.iso G f ≪≫ AddCommGrpCat.kernelIsoKer (G.map f)
    have he : e.inv ≫ G.map (kernel.ι f) = AddCommGrpCat.ofHom (G.map f).hom.ker.subtype := by
      change (AddCommGrpCat.kernelIsoKer (G.map f)).inv ≫ (PreservesKernel.iso G f).inv ≫
        G.map (kernel.ι f) = _
      rw [PreservesKernel.iso_inv_ι,AddCommGrpCat.kernelIsoKer_inv_comp_ι]
    let x : (G.map f).hom.ker := ⟨s,h⟩
    exact ⟨e.inv x,congrArg (fun a => a x) he⟩

private theorem product_section_ext {I : Type u} (N : I → X.Modules) (V : X.Opens)
    (x y : Γ(∏ᶜ N,V))
    (h : ∀ i, (Pi.π N i).app V x = (Pi.π N i).app V y) : x = y := by
  let G := sectionsFunctor V ⋙ forget Ab
  have hG : PreservesLimitsOfShape (Discrete I) G := by dsimp [G]; infer_instance
  let H := isLimitOfPreserves G (limit.isLimit (Discrete.functor N))
  let a : PUnit.{u+1} ⟶ G.obj (∏ᶜ N) := ↾fun _ => x
  let b : PUnit.{u+1} ⟶ G.obj (∏ᶜ N) := ↾fun _ => y
  have he : a = b := H.hom_ext (fun i => by
    ext z
    exact h i.as)
  exact congrArg (fun f => f PUnit.unit) he

private theorem app_piLift_zero_iff {I : Type u} {E : X.Modules} (N : I → X.Modules)
    (f : ∀ i, E ⟶ N i) (V : X.Opens) (x : Γ(E,V)) :
    (Pi.lift f).app V x = 0 ↔ ∀ i, (f i).app V x = 0 := by
  have h (i : I) : (Pi.π N i).app V ((Pi.lift f).app V x) = (f i).app V x :=
    congrArg (fun g : E ⟶ N i => g.app V x) (Pi.lift_comp_π f i)
  constructor
  · intro hz i
    rw [← h i,hz,map_zero]
  · intro hs
    apply product_section_ext N V
    intro i
    rw [h i,hs i,map_zero]

variable {I : Type u} (U : I → X.Opens) {E : X.Modules}
    (N : ∀ i, (U i : Scheme).Modules)
    (p : ∀ i, E.restrict (U i).ι ⟶ N i)

/-- The ambient version of each local marked map obtained by adjunction. -/
def adjointMarkedMap (i : I) :
    E ⟶ (Scheme.Modules.pushforward (U i).ι).obj (N i) :=
  (Scheme.Modules.restrictAdjunction (U i).ι).homEquiv E (N i) (p i)

/-- The kernel of the product of the adjoint marked maps. -/
def gluedKernel : X.Modules :=
  kernel (Pi.lift (adjointMarkedMap U N p))

/-- The natural inclusion of the glued kernel into the marked source. -/
def gluedKernelInclusion : gluedKernel U N p ⟶ E :=
  kernel.ι (Pi.lift (adjointMarkedMap U N p))

/-- The sections of the glued kernel are exactly the sections killed by
every local map on the corresponding intersection. -/
theorem gluedKernel_section_iff (V : X.Opens) (x : Γ(E,V)) :
    (∃ t : Γ(gluedKernel U N p,V), (gluedKernelInclusion U N p).app V t = x) ↔
      ∀ i, (adjointMarkedMap U N p i).app V x = 0 :=
  (exists_kernel_section_iff _ V x).trans (app_piLift_zero_iff _ _ V x)

private theorem app_restrict {E N : X.Modules} (f : E ⟶ N) {V W : X.Opens}
    (k : W ⟶ V) (x : Γ(E,V)) :
    f.app W (E.presheaf.map k.op x) = N.presheaf.map k.op (f.app V x) :=
  congrArg (fun g : Γ(E,V) ⟶ Γ(N,W) => g x) (f.mapPresheaf.naturality k.op)

private theorem pushforward_intersection_restriction_injective (D V : X.Opens)
    (M : (D : Scheme).Modules) :
    Function.Injective (((Scheme.Modules.pushforward D.ι).obj M).presheaf.map
      (homOfLE (inf_le_left : V ⊓ D ≤ V)).op) := by
  let k := (Opens.map D.ι.base).map (homOfLE (inf_le_left : V ⊓ D ≤ V))
  have h : D.ι ⁻¹ᵁ (V ⊓ D) = D.ι ⁻¹ᵁ V := by
    rw [Scheme.Hom.preimage_inf,Scheme.Opens.ι_preimage_self,inf_top_eq]
  have hk : k = eqToHom h := Subsingleton.elim _ _
  have hi : IsIso k := by rw [hk]; infer_instance
  rw [Scheme.Modules.pushforward_obj_presheaf_map]
  exact (ConcreteCategory.bijective_of_isIso (M.presheaf.map k.op)).injective

/-- If the marked kernels agree on pairwise overlaps, restriction of the
glued kernel recovers the local kernel on every subopen of a chart. -/
theorem gluedKernel_section_iff_local
    (hcompat : ∀ (i j : I) (V : X.Opens), V ≤ U i → V ≤ U j → ∀ (x : Γ(E,V)),
      (adjointMarkedMap U N p i).app V x = 0 ↔ (adjointMarkedMap U N p j).app V x = 0)
    (i : I) (V : X.Opens) (hV : V ≤ U i) (x : Γ(E,V)) :
    (∃ t : Γ(gluedKernel U N p,V), (gluedKernelInclusion U N p).app V t = x) ↔
      (p i).app ((U i).ι ⁻¹ᵁ V)
        (((Scheme.Modules.restrictAdjunction (U i).ι).unit.app E).app V x) = 0 := by
  have hi : (adjointMarkedMap U N p i).app V x =
      (p i).app ((U i).ι ⁻¹ᵁ V)
        (((Scheme.Modules.restrictAdjunction (U i).ι).unit.app E).app V x) := by
    rw [adjointMarkedMap, Adjunction.homEquiv_unit]
    rfl
  rw [gluedKernel_section_iff, ← hi]
  refine ⟨fun h => h i, fun h j => ?_⟩
  let d : V ⊓ U j ⟶ V := homOfLE inf_le_left
  have h₁ : (adjointMarkedMap U N p i).app (V ⊓ U j) (E.presheaf.map d.op x) = 0 := by
    rw [app_restrict,h,map_zero]
  have h₂ := (hcompat i j (V ⊓ U j) (inf_le_left.trans hV) inf_le_right _).mp h₁
  apply pushforward_intersection_restriction_injective (U j) V (N j)
  rw [map_zero,← app_restrict]
  exact h₂

end HilbertQuarter.RelativeQuotRestriction
