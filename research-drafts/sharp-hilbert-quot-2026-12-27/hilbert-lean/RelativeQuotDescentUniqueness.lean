import RelativeQuotDescent

/-! # Uniqueness in descent for marked quotient sheaves -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

private theorem kernelComp_eq_zero_of_section
    {X : Scheme.{u}} {E M N : X.Modules} (p : E ⟶ M) (q : E ⟶ N)
    (h : ∀ (U : X.Opens) (x : Γ(E,U)), p.app U x = 0 → q.app U x = 0) :
    kernel.ι p ≫ q = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  exact h U ((kernel.ι p).app U x)
    (congrArg (fun g : kernel p ⟶ M => g.app U x) (kernel.condition p))

/-- A marked epimorphism of sheaves of modules is determined up to
marked isomorphism by its kernels on sections on every open. -/
theorem markedQuotient_iso_of_sectionKernel_iff
    {X : Scheme.{u}} {E M N : X.Modules} (p : E ⟶ M) (q : E ⟶ N) [Epi p] [Epi q]
    (h : ∀ (U : X.Opens) (x : Γ(E,U)), p.app U x = 0 ↔ q.app U x = 0) :
    ∃ e : M ≅ N, p ≫ e.hom = q := by
  let a := kernel.lift q (kernel.ι p) (kernelComp_eq_zero_of_section p q fun U x => (h U x).mp)
  let b := kernel.lift p (kernel.ι q) (kernelComp_eq_zero_of_section q p fun U x => (h U x).mpr)
  have ha : a ≫ kernel.ι q = kernel.ι p := kernel.lift_ι _ _ _
  have hb : b ≫ kernel.ι p = kernel.ι q := kernel.lift_ι _ _ _
  let k : kernel p ≅ kernel q := ⟨a, b,
    (cancel_mono (kernel.ι p)).mp (by simp only [Category.assoc, hb, ha, Category.id_comp]),
    (cancel_mono (kernel.ι q)).mp (by simp only [Category.assoc, ha, hb, Category.id_comp])⟩
  let c := cokernel.mapIso (kernel.ι p) (kernel.ι q) k (Iso.refl E) (by simpa [k] using ha.symm)
  let d (S : X.Modules) (f : E ⟶ S) [Epi f] : cokernel (kernel.ι f) ≅ S :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f))
  have hd (S : X.Modules) (f : E ⟶ S) [Epi f] : cokernel.π (kernel.ι f) ≫ (d S f).hom = f :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel f)) WalkingParallelPair.one
  refine ⟨(d M p).symm ≪≫ c ≪≫ d N q, ?_⟩
  change p ≫ (d M p).inv ≫ c.hom ≫ (d N q).hom = q
  have h' : p ≫ (d M p).inv = cokernel.π (kernel.ι p) :=
    (cancel_mono (d M p).hom).mp (by simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      using (hd M p).symm)
  rw [← Category.assoc p, h']
  simpa [c, cokernel.mapIso] using hd N q

private theorem sectionKernel_imp_of_openCover {X : Scheme.{u}} {I : Type u}
    (U : I → X.Opens) (hcover : IsOpenCover U) {E M N : X.Modules}
    (p : E ⟶ M) (q : E ⟶ N)
    (he : ∀ i, ∃ e : M.restrict (U i).ι ≅ N.restrict (U i).ι,
      (Scheme.Modules.restrictFunctor (U i).ι).map p ≫ e.hom =
        (Scheme.Modules.restrictFunctor (U i).ι).map q)
    (V : X.Opens) (s : Γ(E,V)) (hp : p.app V s = 0) : q.app V s = 0 := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf, N.isSheaf⟩
  apply TopCat.Presheaf.section_ext F V
  intro x hx
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  obtain ⟨e, h⟩ := he i
  let j := (U i).ι
  let W := j ⁻¹ᵁ V
  let k : j ''ᵁ W ⟶ V := homOfLE (j.image_preimage_le V)
  let w : U i := ⟨x, hi⟩
  have hx' : x ∈ j ''ᵁ W := ⟨w, hx, rfl⟩
  have hres {P : X.Modules} (r : E ⟶ P) :
      r.app (j ''ᵁ W) (E.presheaf.map k.op s) = P.presheaf.map k.op (r.app V s) :=
    congrArg (fun g : Γ(E,V) ⟶ Γ(P,j ''ᵁ W) => g s) (r.mapPresheaf.naturality k.op)
  have hp' : p.app (j ''ᵁ W) (E.presheaf.map k.op s) = 0 := by rw [hres p, hp, map_zero]
  have hq' : q.app (j ''ᵁ W) (E.presheaf.map k.op s) = 0 := by
    have hh := congrArg (fun r : E.restrict j ⟶ N.restrict j =>
      r.app W ((E.restrictAppIso j W).inv (E.presheaf.map k.op s))) h
    change e.hom.app W (p.app (j ''ᵁ W) (E.presheaf.map k.op s)) =
      q.app (j ''ᵁ W) (E.presheaf.map k.op s) at hh
    rw [← hh, hp', map_zero]
  have hz : N.presheaf.map k.op (q.app V s) = N.presheaf.map k.op 0 := by
    rw [← hres q, hq', map_zero]
  have hg (t : Γ(N,V)) := TopCat.Presheaf.germ_res_apply F.presheaf k x hx' t
  exact (hg _).symm.trans ((congrArg (fun t => F.presheaf.germ (j ''ᵁ W) x hx' t) hz).trans (hg _))

/-- Local marked isomorphisms on an open cover determine the global
marked quotient. -/
theorem markedQuotient_iso_of_openCover {X : Scheme.{u}} {I : Type u}
    (U : I → X.Opens) (hcover : IsOpenCover U) {E M N : X.Modules}
    (p : E ⟶ M) (q : E ⟶ N) [Epi p] [Epi q]
    (h : ∀ i, ∃ e : M.restrict (U i).ι ≅ N.restrict (U i).ι,
      (Scheme.Modules.restrictFunctor (U i).ι).map p ≫ e.hom =
        (Scheme.Modules.restrictFunctor (U i).ι).map q) :
    ∃ e : M ≅ N, p ≫ e.hom = q := by
  apply markedQuotient_iso_of_sectionKernel_iff p q
  have hinv (i : I) : ∃ e : N.restrict (U i).ι ≅ M.restrict (U i).ι,
      (Scheme.Modules.restrictFunctor (U i).ι).map q ≫ e.hom =
        (Scheme.Modules.restrictFunctor (U i).ι).map p := by
    obtain ⟨e, he⟩ := h i
    refine ⟨e.symm, ?_⟩
    simp only [← he, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  exact fun V s => ⟨sectionKernel_imp_of_openCover U hcover p q h V s,
    sectionKernel_imp_of_openCover U hcover q p hinv V s⟩

end HilbertQuarter.RelativeQuotRestriction
