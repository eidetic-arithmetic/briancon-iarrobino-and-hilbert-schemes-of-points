import SmoothSupportOpenness
import MeshPrimaryExactSplit

/-! # Primary blocks in the product of the actual smooth support quotients -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.PrimaryCertificate
open Matrix MvPolynomial SmoothJets

variable {F S I P : Type} [Field F] [CommRing S] [Algebra F S] [Fintype P]
  {e : ℕ} (x : P → S →ₐ[F] F) (len : P → ℕ)

abbrev localIdeal (i : P) := RingHom.ker (x i).toRingHom ^ len i

variable (N : ∀ i, Submodule (S ⧸ localIdeal x len i) (Fin e → S ⧸ localIdeal x len i))

abbrev LocalPiece (i : P) := (Fin e → S ⧸ localIdeal x len i) ⧸ N i

/-- The product decomposition of a glued support kernel intertwines
multiplication by every element of the actual ambient algebra. -/
theorem glueSupportQuotientEquiv_smul (hJ : Pairwise (fun i j =>
      IsCoprime (localIdeal x len i) (localIdeal x len j)))
    (a : S) (z : (Fin e → S) ⧸ glueSupport (localIdeal x len) N) (i : P) :
    glueSupportQuotientEquiv (K := F) (localIdeal x len) hJ N (a • z) i =
      Ideal.Quotient.mk (localIdeal x len i) a •
        glueSupportQuotientEquiv (K := F) (localIdeal x len) hJ N z i := by
  obtain ⟨w,rfl⟩ := (glueSupport (localIdeal x len) N).mkQ_surjective z
  change (N i).mkQ (reduceSupport (localIdeal x len i) (a • w)) =
    Ideal.Quotient.mk (localIdeal x len i) a •
      (N i).mkQ (reduceSupport (localIdeal x len i) w)
  rw [LinearMap.map_smulₛₗ,map_smul]

omit [Fintype P] in
/-- Over the product of the actual support quotients, the joint
generalized eigenspace at a marked point is exactly its local factor. -/
theorem single_factor_iff_shifted_coordinates (hx : Function.Injective x)
    (q : MvPolynomial I F →ₐ[F] S) (hq : Function.Surjective q)
    (t : P) {n : ℕ} (hn : len t ≤ n) (z : ∀ i, LocalPiece x len N i) :
    (∀ j : I, ∀ i : P,
      Ideal.Quotient.mk (localIdeal x len i)
        ((q (X j) - algebraMap F S (x t (q (X j)))) ^ n) • z i = 0) ↔
      z ∈ Set.range (Pi.single t : LocalPiece x len N t → ∀ i, LocalPiece x len N i) := by
  constructor
  · intro hz
    refine ⟨z t,funext fun i => ?_⟩
    by_cases hi : i = t
    · subst i
      exact Pi.single_eq_same _ _
    · rw [Pi.single_eq_of_ne hi]
      obtain ⟨j,hj⟩ : ∃ j : I, x i (q (X j)) ≠ x t (q (X j)) := by
        by_contra! H
        apply hi
        apply hx
        have he : (x i).comp q = (x t).comp q := MvPolynomial.algHom_ext H
        exact AlgHom.ext fun s => by
          obtain ⟨b,rfl⟩ := hq s
          exact AlgHom.congr_fun he b
      let a := q (X j) - algebraMap F S (x t (q (X j)))
      have ha : x i a ≠ 0 := by simpa [a,sub_ne_zero] using hj
      have hu := (isUnit_jet_of_eval_ne_zero (x := x i) (n := len i) a ha).pow n
      rw [← map_pow] at hu
      exact (hu.smul_eq_zero.mp (hz j i)).symm
  · rintro ⟨w,rfl⟩ j i
    by_cases hi : i = t
    · subst i
      rw [Pi.single_eq_same]
      have ha : q (X j) - algebraMap F S (x t (q (X j))) ∈ RingHom.ker (x t).toRingHom :=
        RingHom.mem_ker.mpr (by simp)
      have hp := Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ha n)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,zero_smul]
    · rw [Pi.single_eq_of_ne hi,smul_zero]

end HilbertQuarter.PrimaryCertificate
