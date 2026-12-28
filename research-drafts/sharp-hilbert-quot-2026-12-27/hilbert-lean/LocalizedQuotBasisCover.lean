import PresentedQuotPrincipalOverlap

/-! # Original polynomial word bases on a principal localization -/

noncomputable section
open scoped Classical BigOperators

namespace HilbertQuarter.QuotPrincipal

universe u

variable {A S V : Type u} [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup V] [Module A V] [Module.Finite A V] [Module.Free A V]

/-- A localized action on a finite free module has the same range as its
restriction. The inverse denominator is already in the original action
algebra by the characteristic polynomial. -/
theorem localized_action_range_le (d : S)
    (σ : Localization.Away d →ₐ[A] Module.End A V) :
    σ.range ≤ (σ.comp (IsScalarTower.toAlgHom A S (Localization.Away d))).range := by
  let ρ := σ.comp (IsScalarTower.toAlgHom A S (Localization.Away d))
  have hd : IsUnit (ρ d).det :=
    LinearMap.isUnit_det _ ((IsLocalization.Away.algebraMap_isUnit d).map σ)
  have he : σ = extendAction ρ d hd :=
    extendAction_unique d fun a => (extendAction_algebraMap ρ d hd a).symm
  have ho : (Ideal.kerLiftAlg ρ).range ≤ ρ.range := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y,rfl⟩
  rintro _ ⟨x,rfl⟩
  apply ho
  change σ x ∈ (Ideal.kerLiftAlg ρ).range
  rw [he,extendAction]
  exact ⟨_,rfl⟩

/-- Generators of the localized action already generate under the
restriction to the original algebra. -/
theorem localized_read_surjective {e : ℕ} (d : S)
    (σ : Localization.Away d →ₐ[A] Module.End A V) (v : Fin e → V)
    (h : Function.Surjective (read σ v)) :
    Function.Surjective (read (σ.comp (IsScalarTower.toAlgHom A S (Localization.Away d))) v) := by
  let ρ := σ.comp (IsScalarTower.toAlgHom A S (Localization.Away d))
  intro u
  obtain ⟨a,rfl⟩ := h u
  have hpre (j : Fin e) : ∃ b : S, ρ b = σ (a j) :=
    localized_action_range_le d σ ⟨a j,rfl⟩
  choose b hb using hpre
  refine ⟨b,?_⟩
  change (∑ j, ρ (b j) (v j)) = ∑ j, σ (a j) (v j)
  simp only [hb]

end HilbertQuarter.QuotPrincipal

namespace HilbertQuarter.QuotScheme
open PolyModule QuotFunctor Overlap QuotPrincipal

variable {K A : Type} [Field K] [Field A] [Algebra K A]
    {m e n : ℕ} (J : Ideal (Pol K m)) (g : Pol K m)

/-- Every finite-colength kernel on the localized ambient affine algebra
has a normalized basis using only original polynomial words. -/
theorem exists_localizedBasisMap_bijective (N : Submodule (LocalizedTest J g A)
    (Fin e → LocalizedTest J g A))
    [Module.Finite A ((Fin e → LocalizedTest J g A) ⧸ N)]
    (hn : Module.finrank A ((Fin e → LocalizedTest J g A) ⧸ N) = n) :
    ∃ i : Index m e n, Coverage.Short i.L n ∧ Function.Bijective (localizedBasisMap i J g N) := by
  let T := LocalizedTest J g A
  let S := PresentedTest (A := A) J
  let V := (Fin e → T) ⧸ N
  let σ : T →ₐ[A] Module.End A V := Algebra.lsmul (A := T) A A _
  let v : Fin e → V := fun j => N.mkQ (Pi.single j 1)
  have hread (a : Fin e → T) : QuotPrincipal.read σ v a = N.mkQ a := by
    change (∑ j, a j • N.mkQ (Pi.single j 1)) = N.mkQ a
    simp only [← map_smul,← map_sum]
    apply congrArg N.mkQ
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using (Pi.basisFun T (Fin e)).sum_repr a
  have hs : Function.Surjective (read σ v) := by
    intro u
    obtain ⟨a,rfl⟩ := N.mkQ_surjective u
    exact ⟨a,hread a⟩
  let d := presentedDenominator (A := A) J g
  let τ := σ.comp (localizedPolynomialMap J g)
  have hr : Function.Surjective (read τ v) := by
    have h := localized_read_surjective d σ v hs
    intro u
    obtain ⟨a,ha⟩ := h u
    choose p hp using fun j => Ideal.Quotient.mk_surjective (a j)
    refine ⟨p,?_⟩
    have he : QuotPrincipal.vectors (presentedPolynomialMap J) p = a := funext hp
    let ρ := σ.comp (IsScalarTower.toAlgHom A S T)
    exact (QuotPrincipal.read_vectors τ v (presentedPolynomialMap J) ρ rfl p).symm.trans
      ((congrArg (read ρ v) he).trans ha)
  exact exists_short_actionBasis τ v hr hn

open MatrixChart ChartRing ChartPoints SmoothJets Jets

/-- After any framed transition, each field-valued quotient on the source
support chart has at least one target word basis. This is the coverage
test for the target determinant cuts. -/
theorem exists_localizedTransitionBasis {m' : ℕ} {I : Ideal (Pol K m')} {t : Pol K m'}
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)
    (i : Index m e n) (p : Localization.Away (principalSupportDet i J g) →ₐ[K] A) :
    ∃ j : Index m' e n, Coverage.Short j.L n ∧
      Function.Bijective (localizedBasisMap j I t
        (principalTransitionKernel F G (principalSupportKernels i J g p).val)) := by
  let W := (principalSupportKernels i J g p).val
  let W' := principalTransitionKernel F G W
  let q := principalSupportPoints i J g p
  let E₀ : ((Fin e → LocalizedTest J g A) ⧸ W) ≃ₗ[A] Space i.L A :=
    supportedQuotientEquiv i J g q.val q.property
  let E := (markedTransitionQuotient (principalAmbientTransition F)
    (principalFrameTransition G) W).symm.trans E₀
  let : Module.Finite A ((Fin e → LocalizedTest I t A) ⧸ W') := Module.Finite.equiv E.symm
  have hn : Module.finrank A ((Fin e → LocalizedTest I t A) ⧸ W') = n :=
    E.finrank_eq.trans ((Module.finrank_pi (R := A) (ι := Col i.L)).trans (col_card _ i.h))
  exact exists_localizedBasisMap_bijective I t W' hn

end HilbertQuarter.QuotScheme
