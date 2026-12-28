import RelativeQuotExtension

/-! # Quasicoherence of extension from an affine open containing the support -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

private def presentationOfIsZero {Y : Scheme.{u}} (M : Y.Modules) (h : IsZero M) :
    M.Presentation := by
  let L := SheafOfModules.free (R := Y.ringCatSheaf) PUnit.{u+1}
  refine SheafOfModules.presentationOfIsCokernelFree (𝟙 L) (0 : L ⟶ M) (by simp) ?_
  refine CokernelCofork.IsColimit.ofπ _ _ (fun _ _ => 0) ?_ (fun _ _ m _ => h.eq_of_src m 0)
  intro T g hg
  exact ((Category.id_comp g).symm.trans hg).symm

/-- Transport a presentation on an open subscheme to the corresponding
presentation over the ambient opens site. -/
def presentationOver {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens)
    (P : (M.restrict U.ι).Presentation) : (M.over U).Presentation := by
  let F := (Scheme.Modules.overEquiv U).inverse
  let a := F.mapIso ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
    ((Scheme.Modules.overEquiv U).unitIso.app (M.over U)).symm
  let u := (U.sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm
  exact (P.map F u).ofIsIso a.hom

private theorem isZero_restrict_of_vanishes {Y : Scheme.{u}} (M : Y.Modules) (W : Y.Opens)
    (hzero : VanishesOn M W) : IsZero (M.restrict W.ι) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  have hV : W.ι ''ᵁ V ≤ W := (W.ι.image_le_opensRange V).trans_eq W.opensRange_ι
  exact (hzero _ hV).allEq _ _

/-- Extension by pushforward across an open immersion is quasicoherent if
the target admits a presentation on the open and vanishes on the
intersection with an open supplement. -/
theorem pushforward_isQuasicoherent_of_presentation {Y : Scheme.{u}} (U W : Y.Opens)
    (N : (U : Scheme).Modules) (P : N.Presentation) (hcover : U ⊔ W = ⊤)
    (hzero : VanishesOn N (U.ι ⁻¹ᵁ W)) :
    ((Scheme.Modules.pushforward U.ι).obj N).IsQuasicoherent := by
  let M := (Scheme.Modules.pushforward U.ι).obj N
  have hW : VanishesOn M W := by
    intro V hV
    change Subsingleton Γ(N,U.ι ⁻¹ᵁ V)
    exact hzero _ (U.ι.preimage_mono hV)
  let e := (Scheme.Modules.restrictFunctorAdjCounitIso U.ι).app N
  let D : Bool → Y.Opens := fun i => if i then U else W
  refine SheafOfModules.QuasicoherentData.isQuasicoherent (M := M)
    { I := Bool, X := D, coversTop := ?_, presentation := ?_ }
  · rw [Opens.coversTop_iff,IsOpenCover]
    apply top_unique
    rw [← hcover]
    exact sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl)
  · intro i
    cases i
    · exact presentationOver M W (presentationOfIsZero _ (isZero_restrict_of_vanishes M W hW))
    · exact presentationOver M U (P.ofIsIso e.inv)

/-- A quasicoherent sheaf on an affine scheme has a presentation by free
sheaves on the whole affine scheme. -/
def affinePresentation (R : CommRingCat.{u}) (M : (Spec R).Modules) [M.IsQuasicoherent] :
    M.Presentation := by
  let N := moduleSpecΓFunctor.obj M
  let s : Set N := Set.univ
  let T := LinearMap.ker (Finsupp.linearCombination R ((↑) : s → N))
  let P := presentationTilde N s (by simp [s]) (T : Set (s →₀ R)) (Submodule.span_eq _)
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := R) M) :=
    (isQuasicoherent_iff_isIso_fromTildeΓ M).mp inferInstance
  exact P.ofIsIso (Scheme.Modules.fromTildeΓ (R := R) M)

/-- A quasicoherent sheaf on an affine open has a presentation on that open. -/
def affineOpenPresentation {Y : Scheme.{u}} (U : Y.Opens) (hU : IsAffineOpen U)
    (N : (U : Scheme).Modules) [N.IsQuasicoherent] : N.Presentation := by
  let e := hU.isoSpec
  let P := affinePresentation _ (N.restrict e.inv)
  let Q := Scheme.Modules.presentationRestrict e.hom P
  let a := (Scheme.Modules.restrictFunctorComp e.hom e.inv).symm.app N ≪≫
    (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app N ≪≫
    (Scheme.Modules.restrictFunctorId (X := (U : Scheme))).app N
  exact Q.ofIsIso a.hom

/-- A marked quasicoherent quotient supported in an affine open extends to
a marked quasicoherent quotient on the ambient scheme. -/
theorem exists_marked_quasicoherent_epi_extension {Y : Scheme.{u}} (U W : Y.Opens)
    (hU : IsAffineOpen U) (E : Y.Modules) (N : (U : Scheme).Modules) [N.IsQuasicoherent]
    (p : E.restrict U.ι ⟶ N) [Epi p] (hcover : U ⊔ W = ⊤) (hzero : VanishesOn N (U.ι ⁻¹ᵁ W)) :
    ∃ q : E ⟶ (Scheme.Modules.pushforward U.ι).obj N, Epi q ∧
      ((Scheme.Modules.pushforward U.ι).obj N).IsQuasicoherent ∧
      (Scheme.Modules.restrictFunctor U.ι).map q ≫
        (Scheme.Modules.restrictAdjunction U.ι).counit.app N = p := by
  obtain ⟨q,hq,he⟩ := exists_marked_epi_extension U.ι E N p W (by simpa using hcover) hzero
  exact ⟨q,hq,pushforward_isQuasicoherent_of_presentation U W N
    (affineOpenPresentation U hU N) hcover hzero,he⟩

end HilbertQuarter.RelativeQuotRestriction
