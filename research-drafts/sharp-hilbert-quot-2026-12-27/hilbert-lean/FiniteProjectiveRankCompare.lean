import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Surjections between finite projective modules of the same rank -/

noncomputable section
open Module LinearMap

namespace HilbertQuarter

/-- Equal rank at every prime forces a surjection of finite projective
modules to be injective. -/
theorem injective_of_surjective_of_rankAtStalk_eq
    {A M N : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Projective A N]
    (f : M →ₗ[A] N) (hf : Function.Surjective f) (hr : rankAtStalk (R := A) M = rankAtStalk (R := A) N) :
    Function.Injective f := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f (LinearMap.id : N →ₗ[A] N) hf
  have hfg (z : N) : f (g z) = z := DFunLike.congr_fun hg z
  let E : (N × f.ker) ≃ₗ[A] M := LinearEquiv.ofBijective (g.coprod f.ker.subtype) (by
    constructor
    · rintro ⟨a, u⟩ ⟨b, v⟩ he
      change g a + (u : M) = g b + (v : M) at he
      have h := congrArg f he
      have hab : a = b := by
        simpa only [map_add, hfg, LinearMap.mem_ker.mp u.property,
          LinearMap.mem_ker.mp v.property, add_zero] using h
      subst b
      exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
    · intro z
      refine ⟨(f z, ⟨z - g (f z), ?_⟩), ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hfg, sub_self]
      · change g (f z) + (z - g (f z)) = z
        abel)
  let r : M →ₗ[A] f.ker := (LinearMap.snd A N f.ker).comp E.symm.toLinearMap
  have hR (z : f.ker) : r (E (0, z)) = z := by simp [r]
  let _ : Module.Finite A f.ker := Module.Finite.of_surjective r (fun z => ⟨_, hR z⟩)
  let _ : Module.Projective A f.ker :=
    Module.Projective.of_split (E.toLinearMap.comp (LinearMap.inr A N f.ker)) r
      (LinearMap.ext hR)
  have hzero : rankAtStalk (R := A) f.ker = 0 := by
    funext p
    have he := congrFun (rankAtStalk_eq_of_equiv E) p
    rw [rankAtStalk_prod, Pi.add_apply, hr] at he
    exact Nat.add_left_cancel (he.trans (Nat.add_zero _).symm)
  let _ : Subsingleton f.ker := rankAtStalk_eq_zero_iff_subsingleton.mp hzero
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨x, LinearMap.mem_ker.mpr hx⟩ : f.ker) 0)

end HilbertQuarter
