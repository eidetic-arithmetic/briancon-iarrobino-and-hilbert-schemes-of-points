import QuotSheafFrames
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! # Restriction of sections in free sheaf frames -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1024

namespace HilbertQuarter.SmoothJets

variable {S : Type} [CommRing S] {e : ℕ}
local notation "RS" => CommRingCat.of S

private theorem tildeFinsupp_hom_single (j : Fin e) :
    (tilde.functor RS).map (ModuleCat.ofHom
      (Finsupp.lsingle j (R := S) (M := S))) ≫ (tildeFinsupp (R := RS) (Fin e)).hom =
      SheafOfModules.ιFree j := by
  let _ : PreservesColimits (tilde.functor RS) := (tilde.adjunction (R := RS)).leftAdjoint_preservesColimits
  let C := (tilde.functor RS).mapCocone (ModuleCat.finsuppCocone RS RS (Fin e))
  let H : IsColimit C := isColimitOfPreserves (tilde.functor RS)
    (ModuleCat.finsuppCoconeIsColimit RS RS (Fin e))
  let E : (Discrete.functor fun (_ : Fin e) ↦ ↧RS) ⋙ tilde.functor RS ≅
      Discrete.functor fun _ ↦ SheafOfModules.unit (Spec RS).ringCatSheaf :=
    Discrete.natIso (fun _ ↦ tildeSelf)
  let H' := (IsColimit.precomposeHomEquiv E.symm C).symm H
  let F := coproductIsCoproduct (fun (_ : Fin e) ↦ SheafOfModules.unit (Spec RS).ringCatSheaf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom H' F ⟨j⟩
  simpa [C, E, H', H, F, tildeSelf, ModuleCat.finsuppCocone, SheafOfModules.ιFree, tildeFinsupp, Category.id_comp, Category.assoc] using! h

/-- The canonical basis of global sections consists of the images of the free sheaf generators. -/
theorem freeSectionsBasis_apply (j : Fin e) :
    freeSectionsBasis (S := S) j =
      (SheafOfModules.ιFree (R := (Spec RS).ringCatSheaf) j).val.app (Opposite.op ⊤)
        (1 : Γ(Spec RS, ⊤)) := by
  let M := ModuleCat.of RS (Fin e →₀ RS)
  let l : ModuleCat.of RS RS ⟶ M := ModuleCat.ofHom (Finsupp.lsingle j)
  let E := (tildeFinsupp (R := RS) (Fin e)).hom
  let a := (tilde.toTildeΓNatIso (R := RS)).hom
  let G := moduleSpecΓFunctor (R := RS)
  have hn := congrArg (fun u : ModuleCat.of RS RS ⟶ G.obj (tilde M) => u (1 : S))
    (a.naturality l)
  have hn' : a.app M (l (1 : S)) =
      G.map ((tilde.functor RS).map l) (a.app (ModuleCat.of RS RS) (1 : S)) := hn
  calc
    _ = G.map E (a.app M (l (1 : S))) := rfl
    _ = G.map E (G.map ((tilde.functor RS).map l) (a.app (ModuleCat.of RS RS) (1 : S))) :=
      congrArg (G.map E) hn'
    _ = G.map ((tilde.functor RS).map l ≫ E) (a.app (ModuleCat.of RS RS) (1 : S)) := by
      rw [Functor.map_comp]
      rfl
    _ = _ := by
      rw [show (tilde.functor RS).map l ≫ E = SheafOfModules.ιFree j from tildeFinsupp_hom_single j]
      change (SheafOfModules.ιFree (R := (Spec RS).ringCatSheaf) j).val.app (.op ⊤)
        (StructureSheaf.toOpenₗ S S (⊤ : (Spec RS).Opens) (1 : S)) = _
      rw [StructureSheaf.toOpenₗ_eq_const, StructureSheaf.const_one]


end HilbertQuarter.SmoothJets

namespace HilbertQuarter.SmoothJets

open AlgebraicGeometry CategoryTheory

variable {R T : CommRingCat} (f : R ⟶ T) [IsOpenImmersion (Spec.map f)]

/-- Restriction of sections to an affine open immersion is semilinear over
the corresponding map of affine coordinate rings. -/
def restrictAffineSections (M : (Spec R).Modules) :
    moduleSpecΓFunctor.obj M →ₛₗ[f.hom] moduleSpecΓFunctor.obj (M.restrict (Spec.map f)) := by
  let U := Spec.map f ''ᵁ (⊤ : (Spec T).Opens)
  let E := M.restrictAppIso (Spec.map f) ⊤
  let l := M.presheaf.map U.leTop.op
  refine { toFun := fun x => E.inv (l x), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change E.inv.hom (l.hom (x + y)) = _
    rw [map_add, map_add]
  · intro r x
    change E.inv (l (r • x)) = f r • E.inv (l x)
    have hE : Function.Injective (fun w : Γ(M.restrict (Spec.map f), ⊤) => E.hom w) := by
      intro a b hab
      simpa only [Iso.hom_inv_id_apply] using congrArg (fun z => E.inv z) hab
    apply hE
    change E.hom (E.inv (l (r • x))) = E.hom (f r • E.inv (l x))
    calc
      _ = l (r • x) := Iso.inv_hom_id_apply E _
      _ = r • l x := M.map_smul_Spec U.leTop.op r x
      _ = r • E.hom (E.inv (l x)) := congrArg (r • ·) (Iso.inv_hom_id_apply E _).symm
      _ = _ := (M.restrictAppIso_smul_Spec f r (E.inv (l x))).symm

end HilbertQuarter.SmoothJets

namespace HilbertQuarter.SmoothJets

variable {R T : CommRingCat} (f : R ⟶ T) [IsOpenImmersion (Spec.map f)]

local notation "i" => Spec.map f
local notation "F" => Scheme.Modules.restrictFunctor i

theorem restrictAffineSections_natural {M N : (Spec R).Modules} (u : M ⟶ N)
    (x : moduleSpecΓFunctor.obj M) :
    restrictAffineSections f N (moduleSpecΓFunctor.map u x) =
      moduleSpecΓFunctor.map ((F).map u) (restrictAffineSections f M x) := by
  let U := i ''ᵁ (⊤ : (Spec T).Opens)
  let V := (⊤ : (Spec R).Opens)
  let hu : Opposite.op V ⟶ Opposite.op U := U.leTop.op
  change N.val.map hu (u.val.app (.op V) x) = u.val.app (.op U) (M.val.map hu x)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (u.val.naturality hu)).symm x

theorem restrictUnit_one :
    moduleSpecΓFunctor.map (Scheme.Modules.restrictUnitIso i).hom
      (restrictAffineSections f (SheafOfModules.unit (Spec R).ringCatSheaf)
        (1 : Γ(Spec R, ⊤))) = (1 : Γ(Spec T, ⊤)) := by
  change ((i).appIso ⊤).hom ((Spec R).presheaf.map (i ''ᵁ (⊤ : (Spec T).Opens)).leTop.op 1) = 1
  rw [map_one, map_one]

end HilbertQuarter.SmoothJets
