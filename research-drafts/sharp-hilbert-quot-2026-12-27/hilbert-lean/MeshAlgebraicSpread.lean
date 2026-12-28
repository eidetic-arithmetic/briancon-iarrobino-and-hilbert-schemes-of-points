import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Specialization of finite algebraic witnesses -/

noncomputable section

namespace HilbertQuarter.AlgebraicSpread

/-- A field-valued point extends to a point of an injective integral
extension after passing to the algebraic closure of its value field. -/
theorem extend_integral {R S F : Type*} [CommRing R] [CommRing S] [Field F]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (ψ : R →+* F) :
    ∃ σ : S →+* AlgebraicClosure F, σ.comp (algebraMap R S) = (algebraMap F _).comp ψ := by
  let p : PrimeSpectrum R := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  let _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  obtain ⟨q,hq⟩ := Algebra.IsIntegral.comap_surjective R S p
  let I := q.asIdeal
  let J := I.comap (algebraMap R S)
  have hJ : J = RingHom.ker ψ := congrArg PrimeSpectrum.asIdeal hq
  let _ : I.IsPrime := q.isPrime
  let _ : J.IsPrime := hJ ▸ RingHom.ker_isPrime ψ
  let α : R ⧸ J →+* S ⧸ I := Ideal.quotientMap I (algebraMap R S) le_rfl
  let β : R ⧸ J →+* AlgebraicClosure F :=
    (algebraMap F _).comp (Ideal.Quotient.lift J ψ (show J ≤ RingHom.ker ψ from hJ.le))
  have hα : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk I (algebraMap R S x) = 0 at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ha)
  have hβ : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    change algebraMap F (AlgebraicClosure F) (ψ x) = 0 at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.symm ▸ (map_eq_zero_iff _ (RingHom.injective _) |>.mp ha))
  let _ : Algebra (R ⧸ J) (S ⧸ I) := α.toAlgebra
  let _ : Algebra (R ⧸ J) (AlgebraicClosure F) := β.toAlgebra
  let _ : Module.IsTorsionFree (R ⧸ J) (S ⧸ I) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hα
  let _ : Module.IsTorsionFree (R ⧸ J) (AlgebraicClosure F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hβ
  let _ : Algebra.IsIntegral (R ⧸ J) (S ⧸ I) :=
    ⟨RingHom.IsIntegral.quotient (algebraMap R S) Algebra.IsIntegral.isIntegral⟩
  let f : S ⧸ I →ₐ[R ⧸ J] AlgebraicClosure F := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk I), ?_⟩
  ext x
  exact f.commutes (Ideal.Quotient.mk J x)

open scoped Classical BigOperators

/-- A finite tuple in an algebraic extension of the generic field lies in
a ring model whose field-valued lifts exist over a nonempty basic open. -/
theorem finite_model {R Q G ι : Type} [CommRing R] [IsDomain R] [Field Q]
    [Algebra R Q] [IsFractionRing R Q] [Field G] [Algebra Q G] [Algebra R G]
    [IsScalarTower R Q G] [Algebra.IsAlgebraic Q G] [Finite ι] (x : ι → G) :
    ∃ r : R, r ≠ 0 ∧
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (j : B →ₐ[R] G) (y : ι → B),
        Function.Injective j ∧ j ∘ y = x ∧
        ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
          ∃ σ : B →+* AlgebraicClosure F, σ.comp (algebraMap R B) = (algebraMap F _).comp ψ := by
  let _ := Fintype.ofFinite ι
  have hint (i : ι) : ∃ d : nonZeroDivisors R, IsIntegral R (d • x i) :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := Q) (nonZeroDivisors R) _
      (Algebra.IsAlgebraic.isAlgebraic (R := Q) (x i)).isIntegral
  choose d hd using hint
  let r := ∏ i, (d i : R)
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.coe_ne_zero (d i)
  have hri (i : ι) : IsIntegral R (r • x i) := by
    obtain ⟨a,ha⟩ : (d i : R) ∣ r := Finset.dvd_prod_of_mem (fun i => (d i : R)) (Finset.mem_univ i)
    rw [ha,mul_comm,mul_smul]
    exact (hd i).smul a
  let S := Algebra.adjoin R (Set.range (fun i => r • x i))
  let _ : Algebra.IsIntegral R S :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i,rfl⟩; exact hri i)
  have hRG : Function.Injective (algebraMap R G) := by
    rw [IsScalarTower.algebraMap_eq R Q G]
    exact (algebraMap Q G).injective.comp (IsFractionRing.injective R Q)
  have hRS : Function.Injective (algebraMap R S) :=
    fun _ _ h => hRG (congrArg Subtype.val h)
  let s := algebraMap R S r
  let B := Localization.Away s
  let f : S →+* G := S.val.toRingHom
  have hfs : IsUnit (f s) := isUnit_iff_ne_zero.mpr (fun h => hr (hRG (h.trans (map_zero _).symm)))
  let j₀ : B →+* G := IsLocalization.Away.lift s hfs
  have hj (a : S) : j₀ (algebraMap S B a) = f a := IsLocalization.Away.lift_eq s hfs a
  let j : B →ₐ[R] G := ⟨j₀,fun a => by
    change j₀ (algebraMap R B a) = _
    rw [IsScalarTower.algebraMap_apply R S B,hj]
    rfl⟩
  have hjinj : Function.Injective j := by
    change Function.Injective j₀
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers s)
    intro a ha
    rw [hj] at ha
    have ha0 : a = (0 : S) := Subtype.ext ha
    rw [ha0,map_zero]
  let a (i : ι) : S := ⟨r • x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let b : B := IsLocalization.Away.invSelf s
  let y (i : ι) : B := algebraMap S B (a i) * b
  have one : f s * j₀ b = 1 := by
    rw [← hj,← map_mul,IsLocalization.Away.mul_invSelf,map_one]
  have hy : j ∘ y = x := by
    funext i
    change j₀ (algebraMap S B (a i) * b) = x i
    rw [map_mul,hj]
    change (r • x i) * j₀ b = x i
    rw [Algebra.smul_def,mul_comm (algebraMap R G r),mul_assoc]
    change x i * (f s * j₀ b) = x i
    rw [one,mul_one]
  refine ⟨r,hr,B,inferInstance,inferInstance,j,y,hjinj,hy,?_⟩
  intro F _ ψ hψ
  obtain ⟨σ,hσ⟩ := extend_integral hRS ψ
  have hσ' (a : R) : σ (algebraMap R S a) = algebraMap F (AlgebraicClosure F) (ψ a) :=
    DFunLike.congr_fun hσ a
  have hisUnit : IsUnit (σ s) := by
    change IsUnit (σ (algebraMap R S r))
    rw [hσ']
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr hψ)
  let τ : B →+* AlgebraicClosure F := IsLocalization.Away.lift s hisUnit
  refine ⟨τ,?_⟩
  ext a
  change τ (algebraMap R B a) = _
  rw [IsScalarTower.algebraMap_apply R S B,IsLocalization.Away.lift_eq,hσ']
  rfl

end HilbertQuarter.AlgebraicSpread
