import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Affine dimension and parameters over a field

Noether normalization controls the upper bound on chains. Going down
makes the reverse height estimate available at a specified rational
point, including the case of an identically zero equation.
-/
noncomputable section
namespace HilbertQuarter.AffineRank
open MvPolynomial Algebra
open scoped Cardinal

variable {K : Type} [Field K] {n : ℕ}

private theorem polynomial_height (f : MvPolynomial (Fin n) K →ₐ[K] K) :
    (n : ℕ∞) ≤ (RingHom.ker f).height := by
  let h (j : ℕ) := aeval (R := K) (fun i : Fin n =>
    if i.val < j then (C (f (X i)) : MvPolynomial (Fin n) K) else X i)
  have step (j : ℕ) (hj : j < n) : RingHom.ker (h j) < RingHom.ker (h (j+1)) := by
    have e : (h (j+1)).comp (h j) = h (j+1) := by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : i.val < j
      · simp [h,hi,hi.not_gt]
      · simp [h,hi]
    refine ⟨fun p hp => ?_, fun hn => ?_⟩
    · rw [RingHom.mem_ker] at hp ⊢
      exact (DFunLike.congr_fun e p).symm.trans (by rw [AlgHom.comp_apply,hp,map_zero])
    · let i : Fin n := ⟨j,hj⟩
      have em := hn (show X i - C (f (X i)) ∈ RingHom.ker (h (j+1)) by
        simp [RingHom.mem_ker,h,i])
      have he : (X i : MvPolynomial (Fin n) K) = C (f (X i)) := by
        simpa [RingHom.mem_ker,h,i,sub_eq_zero] using em
      have bad := congrArg (aeval (fun _ : Fin n => f (X i) + 1) (R := K)) he
      simp at bad
  have H (j : ℕ) (hj : j ≤ n) : (j : ℕ∞) ≤ (RingHom.ker (h j)).height := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      have := RingHom.ker_isPrime (h j)
      have := RingHom.ker_isPrime (h (j+1))
      exact (add_le_add_left (ih (by omega)) _).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (step j hj))
  have e : h n = (Algebra.ofId K _).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [h]
  have he : RingHom.ker (h n) = RingHom.ker f := by
    ext p
    simp [e,RingHom.mem_ker]
  rw [← he]
  exact H n le_rfl

variable (K) (B : Type) [CommRing B] [Algebra K B] [IsDomain B] [FiniteType K B]

theorem normal :
    ringKrullDim B = ↑(trdeg K B).toNat ∧
      ∀ f : B →ₐ[K] K, ((trdeg K B).toNat : ℕ∞) ≤ (RingHom.ker f).height := by
  obtain ⟨s,g,inj,intg⟩ := exists_integral_inj_algHom_of_fg K B
  let P := MvPolynomial (Fin s) K
  let : Algebra P B := g.toRingHom.toAlgebra
  let : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective P B).mpr inj
  let : IsScalarTower K P B := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  let : Algebra.IsIntegral P B := ⟨intg⟩
  let := Algebra.FiniteType.isNoetherianRing K B
  have deg : (trdeg K B).toNat = s := by
    rw [← trdeg_add_eq K P (A := B), trdeg_eq_zero (R := P)]
    simp [P,MvPolynomial.trdeg_of_isDomain]
  rw [deg]
  constructor
  · suffices h : ringKrullDim B = ringKrullDim P by
      simpa [P,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        show ringKrullDim K = 0 from Order.krullDim_eq_zero_of_unique] using h
    apply le_antisymm
    · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap P B))
      intro p q hpq
      exact Ideal.IsIntegral.under_lt_under (R := P) (show p.asIdeal < q.asIdeal from hpq)
    · let f : P →ₐ[K] K := aeval (fun _ => 0)
      have := RingHom.ker_isPrime f
      obtain ⟨q,hq,over⟩ := (inferInstance : Nonempty ((RingHom.ker f).primesOver B))
      refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_isPrime (I := q))
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (RingHom.ker f) q]
      have h : ringKrullDim P = ↑s := by
        simp [P,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          show ringKrullDim K = 0 from Order.krullDim_eq_zero_of_unique]
      rw [h,← WithBot.coe_natCast,WithBot.coe_le_coe]
      exact (polynomial_height f).trans le_self_add
  · intro f
    have := RingHom.ker_isPrime f
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      ((RingHom.ker f).under P) (RingHom.ker f)]
    exact (polynomial_height (f.comp g)).trans le_self_add

theorem cut (f : B →ₐ[K] K) (t : B) (ht : f t = 0) :
    ((trdeg K B).toNat : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ Ideal.span {t}) + 1 := by
  let := Algebra.FiniteType.isNoetherianRing K B
  have := RingHom.ker_isPrime f
  have h := Ideal.height_le_ringKrullDim_quotient_add_one (p := RingHom.ker f)
    (r := t) (RingHom.mem_ker.mpr ht)
  exact le_trans (by exact_mod_cast (normal K B).2 f) h

end HilbertQuarter.AffineRank
