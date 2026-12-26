import HilbertMax.Split

/-!
# A spectral split of the support

A nonunit that is not nilpotent splits a finite algebra into two
nontrivial quotients. The equality `x^(n+1) y = x^n` is the only
stabilization required. If no such element exists, take a scalar in
the spectrum of each variable. This places the ideal over a single
rational point when the field is algebraically closed.
-/

noncomputable section
namespace HilbertMax
open Module MvPolynomial

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {r : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)}

private theorem split_pair {R : Type*} [CommRing R] (A : Ideal R) (x z : R)
    (hx : x ∉ A) (hz : z ∉ A) (hc : IsCoprime x z) (hp : x*z ∈ A) :
    ∃ J L : Ideal R, A < J ∧ A < L ∧ IsCoprime J L ∧ A = J ⊓ L := by
  let J := A ⊔ Ideal.span ({x} : Set R)
  let L := A ⊔ Ideal.span ({z} : Set R)
  have hJ : A < J := lt_of_le_not_ge le_sup_left fun h =>
    hx (h (show x ∈ J from Ideal.mem_sup_right (Ideal.subset_span rfl)))
  have hL : A < L := lt_of_le_not_ge le_sup_left fun h =>
    hz (h (show z ∈ L from Ideal.mem_sup_right (Ideal.subset_span rfl)))
  have hc' : IsCoprime J L := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    rw [← (Ideal.sup_eq_top_iff_isCoprime x z).mpr hc]
    exact sup_le_sup le_sup_right le_sup_right
  refine ⟨J,L,hJ,hL,hc',le_antisymm (le_inf hJ.le hL.le) ?_⟩
  rw [← Ideal.mul_eq_inf_of_isCoprime hc']
  unfold J L
  rw [Ideal.sup_mul]
  refine sup_le Ideal.mul_le_left ?_
  rw [Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton]
  exact sup_le Ideal.mul_le_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp))

theorem split_of_nonunit [FiniteDimensional K (Poly K r ⧸ I)] (u : Poly K r ⧸ I)
    (hu : ¬IsUnit u) (hn : ¬IsNilpotent u) :
    ∃ J L : Ideal (Poly K r), I < J ∧ I < L ∧ IsCoprime J L ∧ I = J ⊓ L := by
  have := IsArtinianRing.of_finite K (Poly K r ⧸ I)
  obtain ⟨n,v,hv⟩ := IsArtinian.exists_pow_succ_smul_dvd u (1 : Poly K r ⧸ I)
  rw [smul_eq_mul,smul_eq_mul,mul_one,pow_succ,mul_assoc] at hv
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
  have hc : IsCoprime x (1-x*y) := ⟨y,1,by ring⟩
  refine split_pair I (x^n) (1-x*y) ?_ ?_ hc.pow_left ?_
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_pow]
    exact fun h => hn ⟨n,h⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_mul,sub_eq_zero]
    exact fun h => hu (IsUnit.of_mul_eq_one _ h.symm)
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,map_pow,map_sub,map_one,map_mul,
    mul_sub,mul_one,hv,sub_self]

theorem support_dichotomy [IsAlgClosed K] [FiniteDimensional K (Poly K r ⧸ I)]
    (hp : 0 < lengthK I) :
    (∃ p : Fin r → K, ∃ n : ℕ, pointIdeal p ^ n ≤ I) ∨
    ∃ J L : Ideal (Poly K r), I < J ∧ I < L ∧ IsCoprime J L ∧ I = J ⊓ L := by
  have : Nontrivial (Poly K r ⧸ I) := nontrivial_of_finrank_pos (R := K) hp
  by_cases h : ∀ x : Poly K r ⧸ I, ¬IsUnit x → IsNilpotent x
  · left
    have hs (i : Fin r) := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K
      (Ideal.Quotient.mk I (X i))
    choose p hp using hs
    have ht : pointIdeal p ≤ I.radical := by
      rw [pointIdeal,Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      have hx := h _ (spectrum.mem_iff.mp (hp i))
      have hy : IsNilpotent (Ideal.Quotient.mk I (X i - C (p i))) := by
        rw [map_sub,C_eq_algebraMap,← neg_sub]
        exact hx.neg
      obtain ⟨n,hn⟩ := hy
      exact ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp ((map_pow _ _ n).trans hn)⟩
    exact ⟨p,Ideal.exists_pow_le_of_le_radical_of_fg ht (IsNoetherian.noetherian _)⟩
  push Not at h
  obtain ⟨u,hu,hn⟩ := h
  exact Or.inr (split_of_nonunit u hu hn)

theorem length_lt [FiniteDimensional K (Poly K r ⧸ I)] {J : Ideal (Poly K r)} (h : I < J) :
    lengthK J < lengthK I := by
  let he := (projQ h.le).restrictScalars K
  have hle : lengthK J ≤ lengthK I :=
    LinearMap.finrank_le_finrank_of_surjective (show Function.Surjective he from projQ_surjective h.le)
  exact lt_of_le_of_ne hle fun heq => h.ne (ideal_eq_of_length h.le heq.symm)

end HilbertMax
