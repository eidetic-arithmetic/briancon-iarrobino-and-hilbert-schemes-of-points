import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import SchemePullbackCompositionPath

/-! # Pasting comparisons for a pulled-back marked frame -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.SmoothJets

open Scheme.Modules SheafOfModules

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

local notation "F" a => Scheme.Modules.pullback a
local notation "Free[" X "," n "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) (Fin n)
local notation "freePull[" a "," n "]" =>
  pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom a) (Fin n)

private theorem pullbackFree_map_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    {M : Y.Modules} {n : ℕ} (p : M ⟶ Free[Y, n]) :
    (F f).map p ≫ (freePull[f, n]).hom =
      (pullbackCongr h).hom.app M ≫ (F g).map p ≫ (freePull[g, n]).hom := by
  subst g
  simp [pullbackCongr]

/-- Two pasted scheme triangles yield the same pulled-back marking of a
free frame, with the canonical composition law for the free pullbacks. -/
theorem pullbackFrame_paste {P Q T R S X : Scheme.{0}}
    (i : P ⟶ Q) (j : Q ⟶ T) (π : T ⟶ X) (v : Q ⟶ R) (a : R ⟶ X)
    (w : P ⟶ S) (d : S ⟶ R) (e₁ : j ≫ π = v ≫ a) (e₂ : i ≫ v = w ≫ d)
    (e : (i ≫ j) ≫ π = w ≫ (d ≫ a)) {n : ℕ} {M : X.Modules}
    (b : (F a).obj M ⟶ Free[R, n])
    (hiv : (pullbackComp i v).inv.app (Free[R, n]) ≫ (F i).map (freePull[v, n]).hom ≫
      (freePull[i, n]).hom = (freePull[(i ≫ v), n]).hom)
    (hwd : (pullbackComp w d).inv.app (Free[R, n]) ≫ (F w).map (freePull[d, n]).hom ≫
      (freePull[w, n]).hom = (freePull[(w ≫ d), n]).hom) :
    (pullbackComp i j).inv.app ((F π).obj M) ≫
      (F i).map ((pullbackComp j π).hom.app M) ≫
      (F i).map ((pullbackCongr e₁).hom.app M) ≫
      (F i).map ((pullbackComp v a).inv.app M) ≫
      (F i).map ((F v).map b) ≫ (F i).map (freePull[v, n]).hom ≫ (freePull[i, n]).hom =
    (pullbackComp (i ≫ j) π).hom.app M ≫ (pullbackCongr e).hom.app M ≫
      (pullbackComp w (d ≫ a)).inv.app M ≫ (F w).map ((pullbackComp d a).inv.app M) ≫
      (F w).map ((F d).map b) ≫ (F w).map (freePull[d, n]).hom ≫ (freePull[w, n]).hom := by
  have hIv : (F i).map (freePull[v, n]).hom ≫ (freePull[i, n]).hom =
      (pullbackComp i v).hom.app (Free[R, n]) ≫ (freePull[(i ≫ v), n]).hom := by
    apply (cancel_epi ((pullbackComp i v).inv.app (Free[R, n]))).mp
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using hiv
  have h₀ : (F i).map ((F v).map b) ≫ (pullbackComp i v).hom.app (Free[R, n]) =
      (pullbackComp i v).hom.app ((F a).obj M) ≫ (F (i ≫ v)).map b :=
    (pullbackComp i v).hom.naturality b
  have h₁ : (F (w ≫ d)).map b ≫ (pullbackComp w d).inv.app (Free[R, n]) =
      (pullbackComp w d).inv.app ((F a).obj M) ≫ (F w).map ((F d).map b) :=
    (pullbackComp w d).inv.naturality b
  rw [hIv, reassoc_of% h₀, pullbackFree_map_congr e₂ b, ← hwd, reassoc_of% h₁,
    ← reassoc_of% (pullbackComp_paste i j π v a w d e₁ e₂ e M)]

end HilbertQuarter.SmoothJets
