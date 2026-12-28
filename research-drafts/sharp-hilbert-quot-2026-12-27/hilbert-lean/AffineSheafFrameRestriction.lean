import AffineFrameSections
import SheafFrameRestrictionCoherence

/-! # Restricting matrices of actual affine sheaf frames -/

noncomputable section
open scoped BigOperators

namespace HilbertQuarter.SmoothJets

open Module

variable {S T M N : Type} [CommRing S] [CommRing T] [AddCommGroup M] [AddCommGroup N]
    [Module S M] [Module T N] {e : ℕ}

/-- A semilinear map carrying both frames to their restrictions carries
the change-of-basis matrix entrywise. -/
theorem basisFrameTransition_semilinear (f : S →+* T) (u : M →ₛₗ[f] N)
    (b c : Basis (Fin e) S M) (b' c' : Basis (Fin e) T N)
    (hb : ∀ i, u (b i) = b' i) (hc : ∀ i, u (c i) = c' i) :
    Units.map f.mapMatrix.toMonoidHom (basisFrameTransition b c) = basisFrameTransition b' c' := by
  apply Units.ext
  ext i j
  change f ((basisFrameTransition b c).val i j) = (basisFrameTransition b' c').val i j
  simp only [basisFrameTransition_entry]
  have hs := congrArg u (b.sum_repr (c j))
  simp only [map_sum, map_smulₛₗ, hb, hc] at hs
  have h := congrArg (fun w => b'.repr w i) hs
  simpa [Finset.sum_apply', Finsupp.smul_apply, Finsupp.single_apply] using h

end HilbertQuarter.SmoothJets

noncomputable section
open AlgebraicGeometry CategoryTheory Module

namespace HilbertQuarter.SmoothJets

set_option backward.isDefEq.respectTransparency false

variable {S T : Type} [CommRing S] [CommRing T] {e : ℕ}
variable {M : (Spec (CommRingCat.of S)).Modules}

private theorem sectionsFrame_at_generator (b : M ≅ SheafOfModules.free (Fin e)) (j : Fin e) :
    sectionsFrame b j = moduleSpecΓFunctor.map (SheafOfModules.ιFree j ≫ b.inv)
      (1 : Γ(Spec (CommRingCat.of S), ⊤)) := by
  unfold sectionsFrame
  rw [Basis.map_apply, freeSectionsBasis_apply]
  let F := moduleSpecΓFunctor (R := CommRingCat.of S)
  let u : SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf ⟶
      SheafOfModules.free (Fin e) := SheafOfModules.ιFree j
  exact congrArg (fun k => k (1 : Γ(Spec (CommRingCat.of S), ⊤))) (F.map_comp u b.inv).symm

private theorem sectionsFrame_restrict (f : CommRingCat.of S ⟶ CommRingCat.of T)
    [IsOpenImmersion (Spec.map f)] (b : M ≅ SheafOfModules.free (Fin e)) (j : Fin e) :
    restrictAffineSections f M (sectionsFrame b j) =
      sectionsFrame (restrictTrivialization (Spec.map f) b) j := by
  let i := Spec.map f
  let O : (Spec (CommRingCat.of S)).Modules := SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf
  let O' : (Spec (CommRingCat.of T)).Modules := SheafOfModules.unit (Spec (CommRingCat.of T)).ringCatSheaf
  let u : O ⟶ M := SheafOfModules.ιFree j ≫ b.inv
  change restrictAffineSections f M (sectionsFrame b j) =
    sectionsFrame (restrictTrivialization i b) j
  rw [sectionsFrame_at_generator, sectionsFrame_at_generator]
  let F := moduleSpecΓFunctor (R := CommRingCat.of T)
  let E := F.mapIso (Scheme.Modules.restrictUnitIso i)
  have ht : restrictAffineSections f O (1 : Γ(Spec (CommRingCat.of S), ⊤)) =
      E.inv (1 : Γ(Spec (CommRingCat.of T), ⊤)) := by
    apply E.toLinearEquiv.injective
    exact (restrictUnit_one f).trans (Iso.inv_hom_id_apply E _).symm
  calc
    _ = F.map ((Scheme.Modules.restrictFunctor i).map u)
        (restrictAffineSections f O (1 : Γ(Spec (CommRingCat.of S), ⊤))) :=
      restrictAffineSections_natural f u _
    _ = F.map ((Scheme.Modules.restrictUnitIso i).inv ≫ (Scheme.Modules.restrictFunctor i).map u)
          (1 : Γ(Spec (CommRingCat.of T), ⊤)) := by rw [ht, Functor.map_comp]; rfl
    _ = _ := congrArg (fun k : O' ⟶ M.restrict i => F.map k (1 : Γ(Spec (CommRingCat.of T), ⊤)))
      (restrictTrivialization_inv_ι i b j).symm

/-- The entrywise restriction of the matrix of transition is the matrix
of the two restricted sheaf frames. -/
theorem sheafFrameTransition_restrict (f : CommRingCat.of S ⟶ CommRingCat.of T)
    [IsOpenImmersion (Spec.map f)] (b c : M ≅ SheafOfModules.free (Fin e)) :
    Units.map f.hom.mapMatrix.toMonoidHom (sheafFrameTransition b c) =
      sheafFrameTransition (restrictTrivialization (Spec.map f) b)
        (restrictTrivialization (Spec.map f) c) :=
  basisFrameTransition_semilinear f.hom (restrictAffineSections f M) (sectionsFrame b) (sectionsFrame c)
    (sectionsFrame _) (sectionsFrame _) (sectionsFrame_restrict f b) (sectionsFrame_restrict f c)

/-- Changing the common source of the two frames preserves their transition matrix. -/
theorem sheafFrameTransition_precomp {N : (Spec (CommRingCat.of S)).Modules}
    (E : N ≅ M) (b c : M ≅ SheafOfModules.free (Fin e)) :
    sheafFrameTransition (E ≪≫ b) (E ≪≫ c) = sheafFrameTransition b c := by
  let F := moduleSpecΓFunctor (R := CommRingCat.of S)
  let u : F.obj M →ₗ[S] F.obj N := (F.mapIso E.symm).toLinearEquiv.toLinearMap
  have h (a : M ≅ SheafOfModules.free (Fin e)) (j : Fin e) :
      u (sectionsFrame a j) = sectionsFrame (E ≪≫ a) j := by
    rw [sectionsFrame_at_generator, sectionsFrame_at_generator]
    let v : SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf ⟶ M :=
      SheafOfModules.ιFree j ≫ a.inv
    change F.map E.inv (F.map v (1 : Γ(Spec (CommRingCat.of S), ⊤))) =
      F.map (SheafOfModules.ιFree j ≫ (E ≪≫ a).inv) (1 : Γ(Spec (CommRingCat.of S), ⊤))
    rw [Iso.trans_inv, ← Category.assoc]
    exact congrArg (fun k => k (1 : Γ(Spec (CommRingCat.of S), ⊤))) (F.map_comp v E.inv).symm
  have he := basisFrameTransition_semilinear (RingHom.id S) u (sectionsFrame b) (sectionsFrame c)
    (sectionsFrame (E ≪≫ b)) (sectionsFrame (E ≪≫ c)) (h b) (h c)
  apply Units.ext
  ext i j
  exact (congrArg (fun (v : (Matrix (Fin e) (Fin e) S)ˣ) => v.val i j) he).symm

end HilbertQuarter.SmoothJets
