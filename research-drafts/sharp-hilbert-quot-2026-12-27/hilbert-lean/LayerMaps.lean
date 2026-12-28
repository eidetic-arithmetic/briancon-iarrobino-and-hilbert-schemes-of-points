import PowerProfile
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Counting maps on one pair of successive quotients
-/
noncomputable section
namespace HilbertQuarter.PowerProfile
open Module
variable {F V W Z : Type} [Field F] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module F V] [Module F W] [Module F Z]
  {A C : Submodule F V} {B D : Submodule F W} {H : Submodule F Z}

def sends (T : Z →ₗ[F] V →ₗ[F] W) (A : Submodule F V) (B : Submodule F W) :
    Submodule F Z where
  carrier := {z | ∀ a ∈ A, T z a ∈ B}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv a ha
    rw [map_add,LinearMap.add_apply]
    exact B.add_mem (hu a ha) (hv a ha)
  smul_mem' := by
    intro t u hu a ha
    rw [map_smul,LinearMap.smul_apply]
    exact B.smul_mem _ (hu a ha)

def descend (T : Z →ₗ[F] V →ₗ[F] W)
    (ha : H ≤ sends T A D) (hb : H ≤ sends T C B) (z : H) :
    (↥A ⧸ C.submoduleOf A) →ₗ[F] ↥(D.map B.mkQ) := by
  let g : A →ₗ[F] D.map B.mkQ :=
    ((B.mkQ.comp (T z.val)).domRestrict A).codRestrict _ (fun a =>
      ⟨_,ha z.property a.val a.property,rfl⟩)
  apply (C.submoduleOf A).liftQ g
  intro a he
  exact Subtype.ext ((Submodule.Quotient.mk_eq_zero B).mpr (hb z.property a.val he))

def descending (T : Z →ₗ[F] V →ₗ[F] W) (ha : H ≤ sends T A D) (hb : H ≤ sends T C B) :
    H →ₗ[F] ((↥A ⧸ C.submoduleOf A) →ₗ[F] ↥(D.map B.mkQ)) where
  toFun := descend T ha hb
  map_add' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := (C.submoduleOf A).mkQ_surjective z
    apply Subtype.ext
    change B.mkQ (T (x.val+y.val) a.val) = B.mkQ (T x.val a.val) + B.mkQ (T y.val a.val)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' t x := by
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := (C.submoduleOf A).mkQ_surjective z
    apply Subtype.ext
    change B.mkQ (T (t • x.val) a.val) = t • B.mkQ (T x.val a.val)
    rw [map_smul,LinearMap.smul_apply,map_smul]

variable [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F Z]

theorem layer_maps (T : Z →ₗ[F] V →ₗ[F] W)
    (hc : C ≤ A) (hd : B ≤ D) (ha : H ≤ sends T A D) (hb : H ≤ sends T C B) :
    finrank F H ≤ finrank F ↥(H ⊓ sends T A B) +
      (finrank F A - finrank F C) * (finrank F D - finrank F B) := by
  let f := descending T ha hb
  have hk : (LinearMap.ker f).map H.subtype ≤ H ⊓ sends T A B := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z.property,fun a h => ?_⟩
    have he := LinearMap.congr_fun (show f z = 0 from hz) ((C.submoduleOf A).mkQ ⟨a,h⟩)
    exact (Submodule.Quotient.mk_eq_zero B).mp (congrArg Subtype.val he)
  have h₁ := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at h₁
  have h₂ := (LinearMap.range f).finrank_le
  rw [finrank_linearMap,quotient_rank hd] at h₂
  have hq := (C.submoduleOf A).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe hc).finrank_eq] at hq
  rw [show finrank F (↥A ⧸ C.submoduleOf A) = finrank F A - finrank F C by omega] at h₂
  have heq := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥H)
    (V₂ := (↥A ⧸ C.submoduleOf A) →ₗ[F] ↥(D.map B.mkQ)) f
  rw [← heq,add_comm]
  exact Nat.add_le_add h₁ h₂

end HilbertQuarter.PowerProfile
