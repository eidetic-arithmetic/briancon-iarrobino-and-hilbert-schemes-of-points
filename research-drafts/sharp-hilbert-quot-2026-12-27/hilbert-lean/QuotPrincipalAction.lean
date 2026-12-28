import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Localizing a finite free action on a principal support open -/

noncomputable section
open scoped Classical BigOperators
open Module

namespace HilbertQuarter.QuotPrincipal

universe u

variable {A S V : Type u} [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup V] [Module A V]

section Action

variable (ρ : S →ₐ[A] Module.End A V) [Module.Finite A V] [Module.Free A V]

private theorem isUnit_quotient_of_action_det (g : S) (hg : IsUnit (ρ g).det) :
    IsUnit (Ideal.Quotient.mk (RingHom.ker ρ.toRingHom) g) := by
  let J := RingHom.ker ρ.toRingHom
  let q := Ideal.Quotient.mk J g
  let P := (ρ g).charpoly
  let f : (S ⧸ J) →ₐ[A] Module.End A V := Ideal.kerLiftAlg ρ
  have hf : f q = ρ g := rfl
  have hzero : Polynomial.aeval q P = 0 := by
    have hinj : Function.Injective f := Ideal.kerLiftAlg_injective ρ
    apply hinj
    rw [map_zero,← Polynomial.aeval_algHom_apply,hf]
    exact (ρ g).aeval_self_charpoly
  have hc : IsUnit (P.coeff 0) := by
    change IsUnit ((ρ g).charpoly.coeff 0)
    rw [Polynomial.coeff_zero_eq_eval_zero,(ρ g).eval_charpoly,map_zero,zero_sub,
      ← neg_one_smul A (ρ g),LinearMap.det_smul]
    exact (isUnit_one.neg.pow _).mul hg
  have h : q * Polynomial.aeval q P.divX + algebraMap A (S ⧸ J) (P.coeff 0) = 0 := by
    have he := congrArg (Polynomial.aeval q) (Polynomial.X_mul_divX_add P)
    simpa only [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,hzero] using he
  let b := algebraMap A (S ⧸ J) (P.coeff 0)
  have hb : IsUnit b := hc.map (algebraMap A (S ⧸ J))
  have he : q * Polynomial.aeval q P.divX = -b := eq_neg_of_add_eq_zero_left h
  exact isUnit_of_mul_isUnit_left (he.symm ▸ hb.neg)

/-- The action extends to the principal localization when multiplication
by the denominator has invertible determinant. -/
def extendAction (g : S) (hg : IsUnit (ρ g).det) : Localization.Away g →ₐ[A] Module.End A V :=
  (Ideal.kerLiftAlg ρ).comp (IsLocalization.Away.liftAlgHom g
    (f := Ideal.Quotient.mkₐ A (RingHom.ker ρ.toRingHom)) (isUnit_quotient_of_action_det ρ g hg))

@[simp] theorem extendAction_algebraMap (g : S) (hg : IsUnit (ρ g).det) (a : S) :
    extendAction ρ g hg (algebraMap S (Localization.Away g) a) = ρ a := by
  let J := RingHom.ker ρ.toRingHom
  exact congrArg (Ideal.kerLiftAlg ρ) (IsLocalization.Away.lift_eq g
    (g := (Ideal.Quotient.mkₐ A J).toRingHom) (isUnit_quotient_of_action_det ρ g hg) a)

omit [Module.Finite A V] [Module.Free A V] in
theorem extendAction_unique (g : S) {f h : Localization.Away g →ₐ[A] Module.End A V}
    (he : ∀ a : S, f (algebraMap S (Localization.Away g) a) =
      h (algebraMap S (Localization.Away g) a)) : f = h := by
  apply AlgHom.toRingHom_injective
  exact IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext he)

/-- Extension of the specified action to the principal localization is
equivalent to invertible determinant on the original finite free module. -/
theorem action_extends_iff (g : S) :
    IsUnit (ρ g).det ↔
      ∃ f : Localization.Away g →ₐ[A] Module.End A V,
        ∀ a : S, f (algebraMap S (Localization.Away g) a) = ρ a := by
  refine ⟨fun hg => ⟨extendAction ρ g hg,extendAction_algebraMap ρ g hg⟩,?_⟩
  rintro ⟨f,hf⟩
  rw [← hf g]
  exact LinearMap.isUnit_det _ ((IsLocalization.Away.algebraMap_isUnit g).map f)

end Action

section Kernels

variable {e : ℕ} (ρ : S →ₐ[A] Module.End A V) (v : Fin e → V)

/-- Evaluate the coefficient vector at the specified quotient generators. -/
def read : (Fin e → S) →ₗ[A] V where
  toFun w := ∑ j, ρ (w j) (v j)
  map_add' a b := by simp [map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [Pi.smul_apply,Algebra.smul_def, map_mul,AlgHom.commutes,mul_apply_eq_comp]
    exact (Finset.smul_sum ..).symm

theorem read_smul (a : S) (w : Fin e → S) :
    read ρ v (a • w) = ρ a (read ρ v w) := by
  simp [read,smul_eq_mul,map_mul,mul_apply_eq_comp,map_sum]

/-- The actual kernel, taken over the acting algebra. -/
def actionKernel : Submodule S (Fin e → S) where
  carrier := {w | read ρ v w = 0}
  zero_mem' := map_zero _
  add_mem' := by
    intro a b ha hb
    change read ρ v (a+b) = 0
    rw [map_add,show read ρ v a = 0 from ha,show read ρ v b = 0 from hb,add_zero]
  smul_mem' a w hw := by
    change read ρ v (a • w) = 0
    rw [read_smul,show read ρ v w = 0 from hw,map_zero]

@[simp] theorem mem_actionKernel (w : Fin e → S) : w ∈ actionKernel ρ v ↔ read ρ v w = 0 := Iff.rfl

variable {T : Type u} [CommRing T] [Algebra A T] (f : S →ₐ[A] T)

/-- Apply an algebra map to the coefficient vector. -/
def vectors : (Fin e → S) → (Fin e → T) := fun a j => f (a j)

theorem read_vectors (σ : T →ₐ[A] Module.End A V)
    (h : σ.comp f = ρ) (w : Fin e → S) :
    read σ v (vectors f w) = read ρ v w := by
  change ∑ j, σ (f (w j)) (v j) = ∑ j, ρ (w j) (v j)
  apply Finset.sum_congr rfl
  intro j _
  exact LinearMap.congr_fun (AlgHom.congr_fun h (w j)) (v j)

theorem kernel_vectors (σ : T →ₐ[A] Module.End A V)
    (h : σ.comp f = ρ) (w : Fin e → S) :
    vectors f w ∈ actionKernel σ v ↔ w ∈ actionKernel ρ v := by
  rw [mem_actionKernel,mem_actionKernel,read_vectors ρ v f σ h]

theorem read_surjective_of_extension (σ : T →ₐ[A] Module.End A V)
    (h : σ.comp f = ρ) (hr : Function.Surjective (read ρ v)) :
    Function.Surjective (read σ v) := by
  intro y
  obtain ⟨w,rfl⟩ := hr y
  exact ⟨vectors f w,read_vectors ρ v f σ h w⟩

variable [Module.Finite A V] [Module.Free A V]

/-- Localization of the kernel means its generated span. The original
kernel is recovered exactly by pulling it back along the coordinate map. -/
theorem away_actionKernel (g : S) (hg : IsUnit (ρ g).det) :
    actionKernel (extendAction ρ g hg) v =
      Submodule.span (Localization.Away g) (vectors (e := e)
        (IsScalarTower.toAlgHom A S (Localization.Away g)) '' (actionKernel ρ v : Set (Fin e → S))) := by
  let T := Localization.Away g
  let σ := extendAction ρ g hg
  let f := IsScalarTower.toAlgHom A S T
  let W := Submodule.span T (vectors f '' (actionKernel ρ v : Set (Fin e → S)))
  have hσ : σ.comp f = ρ := AlgHom.ext (extendAction_algebraMap ρ g hg)
  apply le_antisymm
  · intro w hw
    obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers g) w
    choose a ha using hs
    have he : vectors f a = algebraMap S T (s : S) • w := by
      funext j
      exact (ha j).trans (Algebra.smul_def (s : S) (w j))
    have hm : vectors f a ∈ actionKernel σ v := he ▸ (actionKernel σ v).smul_mem _ hw
    have hap : a ∈ actionKernel ρ v := (kernel_vectors ρ v f σ hσ a).mp hm
    have hW : algebraMap S T (s : S) • w ∈ W := he ▸ Submodule.subset_span ⟨a,hap,rfl⟩
    exact (W.smul_mem_iff_of_isUnit (IsLocalization.map_units T s)).mp hW
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact (kernel_vectors ρ v f σ hσ a).mpr ha

end Kernels

end HilbertQuarter.QuotPrincipal
