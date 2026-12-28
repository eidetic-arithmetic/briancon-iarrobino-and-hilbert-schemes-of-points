import RelativeQuotRestriction

/-! # Extending marked epimorphisms from an open containing their support -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- If a sheaf vanishes on the other member of an open cover, restriction
to the first member detects equality of all morphisms from it. -/
theorem hom_ext_of_restrict_of_vanishes {M N : Y.Modules} {f g : M ⟶ N} (W : Y.Opens)
    (hcover : j.opensRange ⊔ W = ⊤) (hzero : VanishesOn M W)
    (h : (Scheme.Modules.restrictFunctor j).map f = (Scheme.Modules.restrictFunctor j).map g) :
    f = g := by
  let A := Scheme.Modules.restrictAdjunction j
  let G := Scheme.Modules.pushforward j
  have hx : f ≫ A.unit.app N = g ≫ A.unit.app N := by
    calc
      _ = A.unit.app M ≫ G.map ((Scheme.Modules.restrictFunctor j).map f) :=
        A.unit.naturality f
      _ = A.unit.app M ≫ G.map ((Scheme.Modules.restrictFunctor j).map g) := by rw [h]
      _ = _ := (A.unit.naturality g).symm
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  let F : TopCat.Sheaf Ab Y := ⟨N.presheaf,N.isSheaf⟩
  let V := W ⊓ U
  let i₁ : j ''ᵁ j ⁻¹ᵁ U ⟶ U := homOfLE (j.image_preimage_le U)
  let i₂ : V ⟶ U := homOfLE inf_le_right
  have hU : U ≤ (j ''ᵁ j ⁻¹ᵁ U) ⊔ V := by
    rw [j.image_preimage_eq_opensRange_inf, show V = W ⊓ U from rfl,
      ← inf_sup_right,hcover,top_inf_eq]
  apply F.eq_of_locally_eq₂ i₁ i₂ hU
  · have hxU := congrArg
      (fun a : M ⟶ G.obj (N.restrict j) => a.app U x) hx
    exact hxU
  · have hMx : M.presheaf.map i₂.op x = 0 :=
      (hzero V inf_le_left).allEq _ _
    have hf := congrArg (fun a : Γ(M,U) ⟶ Γ(N,V) => a x) (f.mapPresheaf.naturality i₂.op)
    have hg := congrArg (fun a : Γ(M,U) ⟶ Γ(N,V) => a x) (g.mapPresheaf.naturality i₂.op)
    change f.app V (M.presheaf.map i₂.op x) = N.presheaf.map i₂.op (f.app U x) at hf
    change g.app V (M.presheaf.map i₂.op x) = N.presheaf.map i₂.op (g.app U x) at hg
    exact hf.symm.trans (by simpa only [hMx,map_zero] using hg)

omit [IsOpenImmersion j] in
private theorem pushforward_vanishesOn_of_preimage (N : X.Modules) (W : Y.Opens)
    (hzero : VanishesOn N (j ⁻¹ᵁ W)) :
    VanishesOn ((Scheme.Modules.pushforward j).obj N) W := by
  intro U hU
  change Subsingleton Γ(N,j ⁻¹ᵁ U)
  exact hzero _ (j.preimage_mono hU)

/-- A marked epimorphism on the open extends to an epimorphism onto the
pushforward of its target when the target vanishes on the other member
of an open cover. The extension restricts to the given marked map. -/
theorem exists_marked_epi_extension
    (E : Y.Modules) (N : X.Modules) (p : E.restrict j ⟶ N) [Epi p] (W : Y.Opens)
    (hcover : j.opensRange ⊔ W = ⊤) (hzero : VanishesOn N (j ⁻¹ᵁ W)) :
    ∃ q : E ⟶ (Scheme.Modules.pushforward j).obj N, Epi q ∧
      (Scheme.Modules.restrictFunctor j).map q ≫
        (Scheme.Modules.restrictAdjunction j).counit.app N = p := by
  let F := Scheme.Modules.restrictFunctor j
  let A := Scheme.Modules.restrictAdjunction j
  let q := A.homEquiv E N p
  have hq : F.map q ≫ A.counit.app N = p := calc
    _ = (A.homEquiv E N).symm q := (A.homEquiv_counit E N q).symm
    _ = _ := (A.homEquiv E N).symm_apply_apply p
  have : Epi (F.map q ≫ A.counit.app N) := by rw [hq]; infer_instance
  have : Epi (F.map q) := (epi_comp_iff_of_isIso (F.map q) (A.counit.app N)).mp inferInstance
  refine ⟨q,?_,hq⟩
  constructor
  intro P f g h
  apply hom_ext_of_restrict_of_vanishes j W hcover
    (pushforward_vanishesOn_of_preimage j N W hzero)
  change F.map f = F.map g
  apply (cancel_epi (F.map q)).mp
  rw [← F.map_comp,← F.map_comp,h]

/-- A marked quotient carried by an actual closed support in the ambient
scheme extends to a marked quotient on the ambient scheme, whose target
is the pushforward along the map of the support into the ambient scheme. -/
theorem exists_marked_epi_extension_closed_image {Z : Scheme.{u}}
    (k : Z ⟶ X) (hC : IsClosed (Set.range (k ≫ j))) (E : Y.Modules) (M : Z.Modules)
    (p : E.restrict j ⟶ (Scheme.Modules.pushforward k).obj M) [Epi p] :
    ∃ q : E ⟶ (Scheme.Modules.pushforward (k ≫ j)).obj M, Epi q ∧
      ∃ e : ((Scheme.Modules.pushforward (k ≫ j)).obj M).restrict j ≅
        (Scheme.Modules.pushforward k).obj M,
      (Scheme.Modules.restrictFunctor j).map q ≫ e.hom = p := by
  let C := Set.range (k ≫ j)
  let W : Y.Opens := ⟨Cᶜ,hC.isOpen_compl⟩
  have hcover : j.opensRange ⊔ W = ⊤ := by
    apply top_unique
    intro y _
    by_cases h : y ∈ C
    · obtain ⟨z,hz⟩ := h
      exact Or.inl ⟨k z,hz⟩
    · exact Or.inr h
  let C' : Set X := j ⁻¹' C
  have hC' : IsClosed C' := hC.preimage j.continuous
  have hC'k : Set.range k ⊆ C' := by rintro _ ⟨z,rfl⟩; exact ⟨z,rfl⟩
  have hzero : VanishesOn ((Scheme.Modules.pushforward k).obj M) (j ⁻¹ᵁ W) :=
    pushforward_vanishesOn_compl_of_range_subset k M C' hC' hC'k
  obtain ⟨q,hq,hm⟩ := exists_marked_epi_extension j E _ p W hcover hzero
  let F := Scheme.Modules.restrictFunctor j
  let a := (Scheme.Modules.pushforwardComp k j).app M
  let b := asIso ((Scheme.Modules.restrictAdjunction j).counit.app
    ((Scheme.Modules.pushforward k).obj M))
  let e := F.mapIso a.symm ≪≫ b
  refine ⟨q ≫ a.hom,inferInstance,e,?_⟩
  change F.map (q ≫ a.hom) ≫ F.map a.inv ≫
    (Scheme.Modules.restrictAdjunction j).counit.app ((Scheme.Modules.pushforward k).obj M) = _
  have hh : F.map (q ≫ a.hom) ≫ F.map a.inv = F.map q := by
    rw [← F.map_comp,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [← Category.assoc,hh]
  exact hm

end HilbertQuarter.RelativeQuotRestriction
