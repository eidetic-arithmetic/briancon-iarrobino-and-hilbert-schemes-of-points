import RelativeQuotKernelGluing
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! # Recovering compatible marked quotients from an ambient cokernel -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 250000

namespace HilbertQuarter.RelativeQuotRestriction

universe u

variable {X : Scheme.{u}}

private theorem kernel_app_injective {M N : X.Modules} (f : M ⟶ N) (V : X.Opens) :
    Function.Injective ((kernel.ι f).app V) := by
  let H := (evaluation (Opens X)ᵒᵖ Ab.{u}).obj (Opposite.op V)
  let G := Scheme.Modules.toPresheaf X ⋙ H
  have : PreservesLimitsOfShape WalkingParallelPair H :=
    evaluation_preservesLimitsOfShape (J := WalkingParallelPair) (Opposite.op V)
  have : PreservesLimitsOfShape WalkingParallelPair G :=
    comp_preservesLimitsOfShape (Scheme.Modules.toPresheaf X) H
  have : G.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : Mono (G.map (kernel.ι f)) := mono_of_isLimit_fork
    (isLimitOfHasKernelOfPreservesLimit G f)
  exact (AddCommGrpCat.mono_iff_injective _).mp this

variable {I : Type u} (U : I → X.Opens) {E : X.Modules}
    (N : ∀ i, (U i : Scheme).Modules)
    (p : ∀ i, E.restrict (U i).ι ⟶ N i)

variable (hcompat : ∀ (i j : I) (V : X.Opens), V ≤ U i → V ≤ U j → ∀ (x : Γ(E,V)),
  (adjointMarkedMap U N p i).app V x = 0 ↔ (adjointMarkedMap U N p j).app V x = 0)

private theorem adjointMarkedMap_restrict (i : I) :
    (Scheme.Modules.restrictFunctor (U i).ι).map (adjointMarkedMap U N p i) ≫
      (Scheme.Modules.restrictAdjunction (U i).ι).counit.app (N i) = p i := by
  let A := Scheme.Modules.restrictAdjunction (U i).ι
  exact (A.homEquiv_counit E (N i) (adjointMarkedMap U N p i)).symm.trans
    ((A.homEquiv E (N i)).symm_apply_apply (p i))

private theorem globalKernel_comp_adjointMarkedMap (i : I) :
    gluedKernelInclusion U N p ≫ adjointMarkedMap U N p i = 0 := by
  rw [← Pi.lift_comp_π (adjointMarkedMap U N p) i,← Category.assoc,
    show gluedKernelInclusion U N p ≫ Pi.lift (adjointMarkedMap U N p) = 0 from
      kernel.condition _, zero_comp]

private theorem restrictGluedKernel_comp_marked (i : I) :
    (Scheme.Modules.restrictFunctor (U i).ι).map (gluedKernelInclusion U N p) ≫ p i = 0 := by
  let F := Scheme.Modules.restrictFunctor (U i).ι
  let A := Scheme.Modules.restrictAdjunction (U i).ι
  have h : F.map (adjointMarkedMap U N p i) ≫ A.counit.app (N i) = p i :=
    adjointMarkedMap_restrict U N p i
  rw [← h,← F.map_comp_assoc,globalKernel_comp_adjointMarkedMap,F.map_zero,zero_comp]

include hcompat in
private theorem restrictGluedKernel_section_iff (i : I) (W : (U i : Scheme).Opens)
    (x : Γ(E.restrict (U i).ι,W)) :
    (∃ t : Γ((gluedKernel U N p).restrict (U i).ι,W),
      ((Scheme.Modules.restrictFunctor (U i).ι).map (gluedKernelInclusion U N p)).app W t = x) ↔
      (p i).app W x = 0 := by
  let j := (U i).ι
  let F := Scheme.Modules.restrictFunctor j
  let G := Scheme.Modules.pushforward j
  let V := j ''ᵁ W
  let K := gluedKernel U N p
  let a := adjointMarkedMap U N p i
  let k := gluedKernelInclusion U N p
  let r := E.restrictAppIso j W
  let s := K.restrictAppIso j W
  let b : Γ(G.obj (N i),V) ≅ Γ(N i,W) :=
    ((G.obj (N i)).restrictAppIso j W).symm ≪≫
    asIso (((Scheme.Modules.restrictAdjunction j).counit.app (N i)).app W)
  have hk (t : Γ(K.restrict j,W)) :
      r.hom ((F.map k).app W t) = k.app V (s.hom t) := rfl
  have hp : (p i).app W x = b.hom (a.app V (r.hom x)) := by
    have he := congrArg (fun m : E.restrict j ⟶ N i => m.app W x)
      (adjointMarkedMap_restrict U N p i)
    exact he.symm
  have hV : V ≤ U i := (j.image_le_opensRange W).trans_eq (U i).opensRange_ι
  have hrec := gluedKernel_section_iff_local U N p hcompat i V hV (r.hom x)
  have ha : a.app V (r.hom x) =
      (p i).app (j ⁻¹ᵁ V) (((Scheme.Modules.restrictAdjunction j).unit.app E).app V (r.hom x)) := by
    change (adjointMarkedMap U N p i).app V (r.hom x) = _
    rw [adjointMarkedMap, Adjunction.homEquiv_unit]
    rfl
  rw [← ha] at hrec
  have hlift : (∃ t : Γ(K.restrict j,W), (F.map k).app W t = x) ↔
      ∃ t : Γ(K,V), k.app V t = r.hom x := by
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨s.hom t,(hk t).symm⟩
    · rintro ⟨t,ht⟩
      refine ⟨s.inv t,(ConcreteCategory.bijective_of_isIso r.hom).injective ?_⟩
      rw [hk,Iso.inv_hom_id_apply,ht]
  refine hlift.trans (hrec.trans ?_)
  rw [hp]
  constructor
  · intro h
    rw [h,map_zero]
  · intro h
    exact (ConcreteCategory.bijective_of_isIso b.hom).injective
      (h.trans (AddCommGrpCat.Hom.hom b.hom).map_zero.symm)

include hcompat in
private def restrictGluedKernelIso (i : I) :
    (gluedKernel U N p).restrict (U i).ι ≅ kernel (p i) := by
  let j := (U i).ι
  let F := Scheme.Modules.restrictFunctor j
  let K := gluedKernel U N p
  let k := gluedKernelInclusion U N p
  let d := kernel.lift (p i) (F.map k) (restrictGluedKernel_comp_marked U N p i)
  have hd : d ≫ kernel.ι (p i) = F.map k := kernel.lift_ι _ _ _
  letI : IsIso d := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let V := j ''ᵁ W
    let e := E.restrictAppIso j W
    let r := K.restrictAppIso j W
    have hr (t : Γ(K.restrict j,W)) : e.hom ((F.map k).app W t) = k.app V (r.hom t) := rfl
    have hda (t : Γ(K.restrict j,W)) :
        (kernel.ι (p i)).app W (d.app W t) = (F.map k).app W t :=
      congrArg (fun m : K.restrict j ⟶ E.restrict j => m.app W t) hd
    constructor
    · intro x y h
      apply (ConcreteCategory.bijective_of_isIso r.hom).injective
      apply kernel_app_injective _ V
      change k.app V (r.hom x) = k.app V (r.hom y)
      calc
        _ = e.hom ((F.map k).app W x) := (hr x).symm
        _ = e.hom ((kernel.ι (p i)).app W (d.app W x)) := congrArg e.hom (hda x).symm
        _ = e.hom ((kernel.ι (p i)).app W (d.app W y)) :=
          congrArg (fun z => e.hom ((kernel.ι (p i)).app W z)) h
        _ = e.hom ((F.map k).app W y) := congrArg e.hom (hda y)
        _ = _ := hr y
    · intro y
      let x := (kernel.ι (p i)).app W y
      have hx : (p i).app W x = 0 := congrArg
        (fun m : kernel (p i) ⟶ N i => m.app W y) (kernel.condition (p i))
      obtain ⟨t,ht⟩ := (restrictGluedKernel_section_iff U N p hcompat i W x).mpr hx
      exact ⟨t,kernel_app_injective _ W ((hda t).trans ht)⟩
  exact asIso d

/-- The ambient marked quotient obtained from the compatible local kernels. -/
def gluedMarkedQuotient : X.Modules :=
  cokernel (gluedKernelInclusion U N p)

/-- The marked map into the quotient of the ambient source by the glued kernel. -/
def gluedMarkedQuotientMap : E ⟶ gluedMarkedQuotient U N p :=
  cokernel.π (gluedKernelInclusion U N p)

instance : Epi (gluedMarkedQuotientMap U N p) :=
  inferInstanceAs (Epi (cokernel.π _))

include hcompat in
/-- The ambient cokernel restricts to the original marked quotient on
each open of the compatible family. -/
theorem gluedMarkedQuotient_recovers (i : I) [Epi (p i)] :
    ∃ e : (gluedMarkedQuotient U N p).restrict (U i).ι ≅ N i,
      (Scheme.Modules.restrictFunctor (U i).ι).map (gluedMarkedQuotientMap U N p) ≫ e.hom = p i := by
  let F := Scheme.Modules.restrictFunctor (U i).ι
  let j := gluedKernelInclusion U N p
  let e := restrictGluedKernelIso U N p hcompat i
  have h : e.hom ≫ kernel.ι (p i) = F.map j := kernel.lift_ι _ _ _
  let c : cokernel (kernel.ι (p i)) ≅ N i :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (p i)))
  let a := PreservesCokernel.iso F j ≪≫ cokernel.mapIso _ _ e (Iso.refl _) (by simpa using h.symm) ≪≫ c
  refine ⟨a,?_⟩
  change F.map (cokernel.π j) ≫
    (PreservesCokernel.iso F j).hom ≫
      (cokernel.mapIso _ _ e (Iso.refl _) (by simpa using h.symm)).hom ≫ c.hom = p i
  rw [PreservesCokernel.π_iso_hom_assoc]
  simp [c,cokernel.mapIso]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (p i))) WalkingParallelPair.one

end HilbertQuarter.RelativeQuotRestriction
