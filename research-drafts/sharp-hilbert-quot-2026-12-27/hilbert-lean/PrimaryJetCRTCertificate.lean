import PrimaryJetSupportProduct

/-! # Constructing the exact matrix certificate from the actual support product -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.PrimaryCertificate
open Matrix MvPolynomial SmoothJets

variable {F S I P C V G : Type} [Field F] [CommRing S] [Algebra F S]
  [Fintype I] [Fintype C] [Fintype V]
  {e : ℕ} (x : P → S →ₐ[F] F) (len : P → ℕ)
  (N : ∀ i, Submodule (S ⧸ localIdeal x len i) (Fin e → S ⧸ localIdeal x len i))

/-- A CRT decomposition of the ambient action supplies a polynomial
primary certificate for any marked factor and any basis of that factor. -/
theorem exists_crt_primary_certificate (hx : Function.Injective x)
    (q : MvPolynomial I F →ₐ[F] S) (hq : Function.Surjective q)
    (t : P) (hn : len t ≤ Fintype.card C)
    (A : (C → F) ≃ₗ[F] ∀ i, LocalPiece x len N i)
    (B : (V → F) ≃ₗ[F] LocalPiece x len N t)
    (T : I → Matrix C C F) (u : G → C → F)
    (hA : ∀ j z i, A (T j *ᵥ z) i =
      Ideal.Quotient.mk (localIdeal x len i) (q (X j)) • A z i) :
    ∃ (D : Split I C V F) (v : G → V → F), IsPrimary T u v D ∧
      (∀ j, D.atPoint j = x t (q (X j))) ∧
      ∀ j z, B (D.centered j *ᵥ z) =
        Ideal.Quotient.mk (localIdeal x len t)
          (q (X j) - algebraMap F S (x t (q (X j)))) • B z := by
  let p (j : I) := x t (q (X j))
  let a (j : I) := q (X j) - algebraMap F S (p j)
  let em := (A.symm.toLinearMap.comp
    (LinearMap.single F (LocalPiece x len N) t)).comp B.toLinearMap
  let re := B.symm.toLinearMap.comp ((LinearMap.proj t).comp A.toLinearMap)
  let cen (j : I) := (B.symm.toLinearMap.comp
    (Algebra.lsmul F F (A := S ⧸ localIdeal x len t) (M := LocalPiece x len N t)
      (Ideal.Quotient.mk _ (a j)))).comp B.toLinearMap
  let U (j : I) := T j - p j • 1
  let emM := em.toMatrix'
  let reM := re.toMatrix'
  let cenM (j : I) := (cen j).toMatrix'
  have hem (z : V → F) : emM *ᵥ z = A.symm (Pi.single t (B z)) := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hre (z : C → F) : reM *ᵥ z = B.symm (A z t) := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hcen (j : I) (z : V → F) :
      cenM j *ᵥ z = B.symm (Ideal.Quotient.mk (localIdeal x len t) (a j) • B z) := by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hU (j : I) (z : C → F) (i : P) :
      A (U j *ᵥ z) i = Ideal.Quotient.mk (localIdeal x len i) (a j) • A z i := by
    rw [show U j = T j - p j • 1 from rfl,Matrix.sub_mulVec,Matrix.smul_mulVec,
      Matrix.one_mulVec,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,hA]
    change _ = Ideal.Quotient.mkₐ F (localIdeal x len i)
      (q (X j) - algebraMap F S (p j)) • A z i
    rw [map_sub,AlgHom.commutes,sub_smul,algebraMap_smul]
    rfl
  have hpow (j : I) (n : ℕ) (z : C → F) (i : P) :
      A (U j ^ n *ᵥ z) i = Ideal.Quotient.mk (localIdeal x len i) (a j ^ n) • A z i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,hU,ih,pow_succ',map_mul,mul_smul]
  have hleft : reM * emM = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro z
    change (reM * emM) *ᵥ z = 1 *ᵥ z
    rw [← Matrix.mulVec_mulVec,hem,hre,LinearEquiv.apply_symm_apply,Pi.single_eq_same,
      LinearEquiv.symm_apply_apply,Matrix.one_mulVec]
  have hEm (j : I) : U j * emM = emM * cenM j := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro z
    change (U j * emM) *ᵥ z = (emM * cenM j) *ᵥ z
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hem,hem,hcen,LinearEquiv.apply_symm_apply]
    apply A.injective
    funext i
    rw [hU,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    by_cases hi : i = t
    · subst i
      simp only [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi,smul_zero]
  have hRe (j : I) : reM * U j = cenM j * reM := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro z
    change (reM * U j) *ᵥ z = (cenM j * reM) *ᵥ z
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hre,hcen,hre,hU,LinearEquiv.apply_symm_apply]
  have hfull : Set.range emM.mulVec =
      {z | ∀ j, z ∈ Module.End.maxGenEigenspace (T j).toLin' (p j)} := by
    ext z
    change z ∈ Set.range emM.mulVec ↔
      ∀ j, z ∈ Module.End.maxGenEigenspace (T j).toLin' (p j)
    simp only [centered_mem_maxGenEigenspace_iff T p]
    change z ∈ Set.range emM.mulVec ↔ ∀ j, U j ^ Fintype.card C *ᵥ z = 0
    have hfactor : z ∈ Set.range emM.mulVec ↔ A z ∈
        Set.range (Pi.single t : LocalPiece x len N t → ∀ i, LocalPiece x len N i) := by
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨B w, by rw [hem,LinearEquiv.apply_symm_apply]⟩
      · rintro ⟨w,hw⟩
        refine ⟨B.symm w,A.injective ?_⟩
        rw [hem,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
        exact hw
    rw [hfactor,← single_factor_iff_shifted_coordinates x len N hx q hq t hn]
    constructor
    · intro hz j
      apply A.injective
      funext i
      rw [hpow]
      exact (hz j i).trans (congrFun (map_zero A) i).symm
    · intro hz j i
      have he := congrFun (congrArg A (hz j)) i
      rw [hpow,map_zero,Pi.zero_apply] at he
      exact he
  obtain ⟨R,hR⟩ := exists_primary_certificate T p cenM emM reM u hleft hEm hRe hfull
  refine ⟨⟨p,cenM,emM,reM,R⟩,fun j => reM *ᵥ u j,hR,fun _ => rfl,?_⟩
  intro j z
  rw [show (⟨p,cenM,emM,reM,R⟩ : Split I C V F).centered j = cenM j from rfl,
    hcen,LinearEquiv.apply_symm_apply]

end HilbertQuarter.PrimaryCertificate
