import RelativeQuotRestriction

/-! # Vanishing on the inverse image of an open -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

/-- Vanishing on an open is the zero-object property of the restriction. -/
theorem vanishesOn_iff_isZero_restrict {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) :
    VanishesOn M U ↔ IsZero (M.restrict U.ι) := by
  constructor
  · intro h
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Scheme.Modules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    have hV : U.ι ''ᵁ V ≤ U := (U.ι.image_le_opensRange V).trans_eq U.opensRange_ι
    exact (h _ hV).allEq _ _
  · intro h V hV
    let W := U.ι ⁻¹ᵁ V
    have hVW : U.ι ''ᵁ W = V := by
      rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.mpr hV]
    have hz : Subsingleton Γ(M.restrict U.ι, W) := by
      have he := (IsZero.iff_id_eq_zero _).mp h
      have hz (x : Γ(M.restrict U.ι, W)) : x = 0 :=
        congrArg (fun p : M.restrict U.ι ⟶ M.restrict U.ι => p.app W x) he
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
    change Subsingleton Γ(M, U.ι ''ᵁ W) at hz
    rwa [hVW] at hz

/-- Pullback of a sheaf vanishing on an open vanishes on its inverse image. -/
theorem VanishesOn.pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
    {U : Y.Opens} (h : VanishesOn M U) :
    VanishesOn ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) := by
  let j := (f ⁻¹ᵁ U).ι
  let g := f ∣_ U
  let P := Scheme.Modules.pullback g
  have h0 := (vanishesOn_iff_isZero_restrict M U).mp h
  let a := (Scheme.Modules.restrictFunctorIsoPullback j).app ((Scheme.Modules.pullback f).obj M)
  let b := (Scheme.Modules.pullbackComp j f).app M
  let c := (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app M
  let d := (Scheme.Modules.pullbackComp g U.ι).app M
  let e := P.mapIso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M)
  apply (vanishesOn_iff_isZero_restrict _ _).mpr
  exact (a ≪≫ b ≪≫ c ≪≫ d.symm ≪≫ e.symm).isZero_iff.mpr (P.map_isZero h0)

/-- A comparison of the restricted markings extends to the full pullback
when the inverse image of the original support and the new support are in
the common open. -/
theorem markedPullback_same_of_restrict {X Y Z : Scheme.{u}} (f : Y ⟶ X)
    (j : Z ⟶ Y) [IsOpenImmersion j] {E M : X.Modules} {N : Y.Modules}
    (p : E ⟶ M) (q : (Scheme.Modules.pullback f).obj E ⟶ N)
    (C : Set X) (D : Set Y) (hC : IsClosed C) (hD : IsClosed D)
    (hCj : f ⁻¹' C ⊆ j.opensRange) (hDj : D ⊆ j.opensRange)
    (hM : VanishesOn M ⟨Cᶜ, hC.isOpen_compl⟩)
    (hN : VanishesOn N ⟨Dᶜ, hD.isOpen_compl⟩)
    (a : ((Scheme.Modules.pullback f).obj M).restrict j ≅ N.restrict j)
    (ha : (Scheme.Modules.restrictFunctor j).map ((Scheme.Modules.pullback f).map p) ≫ a.hom =
      (Scheme.Modules.restrictFunctor j).map q) :
    ∃ b : (Scheme.Modules.pullback f).obj M ≅ N, (Scheme.Modules.pullback f).map p ≫ b.hom = q := by
  let L : Set Y := (f ⁻¹' C) ∪ D
  have hL : IsClosed L := (hC.preimage f.continuous).union hD
  have hM' := hM.pullback f
  refine markedQuotient_same_of_restrict j _ _ _ _ q L hL (Set.union_subset hCj hDj)
    ?_ ?_ a ha
  · intro V hV
    exact hM' V (fun x hx hxC => hV hx (Or.inl hxC))
  · intro V hV
    exact hN V (fun x hx hxD => hV hx (Or.inr hxD))

end HilbertQuarter.RelativeQuotRestriction
