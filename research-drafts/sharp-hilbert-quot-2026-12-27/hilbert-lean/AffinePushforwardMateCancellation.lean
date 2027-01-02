import RelativeQuotAffinePushforwardMate
import AffinePushforwardMateConjugation

/-! # Agreement of the affine pushforward comparison with the adjunction mate -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace HilbertQuarter.RelativeQuotRestriction

open AffineSheaves

set_option backward.isDefEq.respectTransparency false

section AbstractSquare

variable {A B C D : CommRingCat.{0}}
    (f : A ⟶ B) (g : A ⟶ C) (i : B ⟶ D) (j : C ⟶ D)
    (w : Spec.map i ≫ Spec.map f = Spec.map j ≫ Spec.map g) (M : ModuleCat.{0} B)

private abbrev restrictedModule {R S : CommRingCat.{0}} (f : R ⟶ S)
    (M : ModuleCat.{0} S) : ModuleCat.{0} R := (ModuleCat.restrictScalars f.hom).obj M

private abbrev extendedModule {S W : CommRingCat.{0}} (i : S ⟶ W)
    (M : ModuleCat.{0} S) : ModuleCat.{0} W := (ModuleCat.extendScalars i.hom).obj M

local notation "P₀" => restrictedModule f M
local notation "Q₀" => extendedModule i M
local notation "GG" => Scheme.Modules.pullback (Spec.map g)
local notation "PJ" => Scheme.Modules.pushforward (Spec.map j)
local notation "TC" => tilde.functor C

/-- An affine base-change comparison is the mate if its conjugate has
the prescribed action on scalar extension generators. -/
theorem affinePushforwardMate_eq_of_conjugation
    (b : (GG).obj ((Scheme.Modules.pushforward (Spec.map f)).obj (tilde M)) ⟶
      (PJ).obj ((Scheme.Modules.pullback (Spec.map i)).obj (tilde M)))
    (c : (ModuleCat.extendScalars g.hom).obj P₀ ⟶ (ModuleCat.restrictScalars j.hom).obj Q₀)
    (hc : ∀ x : P₀, c ((1 : C) ⊗ₜ[A, g.hom] x) =
      (show (ModuleCat.restrictScalars j.hom).obj Q₀ from
        (1 : D) ⊗ₜ[B, i.hom] (show M from x)))
    (hb : (GG).map (tildeRestrictScalarsIso f M).hom ≫ b ≫
        (PJ).map ((tildePullback i).hom.app M) =
      (tildePullback g).hom.app P₀ ≫ (TC).map c ≫ (tildeRestrictScalarsIso j Q₀).hom) :
    modulePushforwardBaseChangeMate w (tilde M) = b := by
  let q := (GG).mapIso (tildeRestrictScalarsIso f M)
  let u := (PJ).mapIso ((tildePullback i).app M)
  let p : (GG).obj (tilde P₀) ⟶ (PJ).obj (tilde Q₀) := (tildePullback g).hom.app P₀ ≫ (TC).map c ≫ (tildeRestrictScalarsIso j Q₀).hom
  have ha : q.hom ≫ modulePushforwardBaseChangeMate w (tilde M) ≫ u.hom = p :=
    affinePushforwardMate_conjugated f g i j w M c hc
  have hbb : q.hom ≫ b ≫ u.hom = p := hb
  exact (cancel_mono u.hom).mp ((cancel_epi q.hom).mp (ha.trans hbb.symm))

end AbstractSquare

end HilbertQuarter.RelativeQuotRestriction
