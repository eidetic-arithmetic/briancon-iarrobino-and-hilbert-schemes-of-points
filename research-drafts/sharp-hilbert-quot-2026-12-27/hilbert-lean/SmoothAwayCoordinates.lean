import SmoothAwayJets

/-! # Coefficient-natural coordinates from a principal smooth chart -/

open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

universe u

variable {K S A B ι : Type u} [CommRing K] [CommRing S] [CommRing A] [CommRing B]
    [Algebra K S] [Algebra K A] [Algebra K B]

/-- A chosen étale chart on a principal open gives coordinates on the jet
in the original affine algebra. -/
noncomputable def awayPointedJetEquiv (g : S) (c : MvPolynomial ι K →ₐ[K] Localization.Away g)
    (hc : c.Etale) (x : S →ₐ[K] A) (hx : IsUnit (x g)) {n : ℕ} (hn : 0 < n) :
    (MvPolynomial ι A ⧸ MvPolynomial.idealOfVars ι A ^ n) ≃ₐ[A] Jet (relativeAugmentation x) n :=
  (pointedJetEquiv c (awaySection g x hx) hc hn).trans (awayJetEquiv g x hx hn).symm

private theorem pointedJetEquiv_congr {T : Type u} [CommRing T] [Algebra K T]
    (c : MvPolynomial ι K →ₐ[K] T) (hc : c.Etale)
    {x y : T →ₐ[K] B} (h : x = y) {n : ℕ} (hn : 0 < n)
    (b : MvPolynomial ι B ⧸ MvPolynomial.idealOfVars ι B ^ n) :
    Ideal.quotientEquivAlgOfEq K
      (show RingHom.ker (relativeAugmentation x).toRingHom ^ n =
          RingHom.ker (relativeAugmentation y).toRingHom ^ n from congrArg
        (fun s : T →ₐ[K] B => RingHom.ker (relativeAugmentation s).toRingHom ^ n) h)
      (pointedJetEquiv c x hc hn b) = pointedJetEquiv c y hc hn b := by
  subst y
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (pointedJetEquiv c x hc hn b)
  rw [← ha]
  rfl

/-- Local pointed coordinates reconstruct the original finite neighborhood
and specialize using the same polynomials after any coefficient extension. -/
theorem awayPointedJetEquiv_natural (g : S) (c : MvPolynomial ι K →ₐ[K] Localization.Away g)
    (hc : c.Etale) (x : S →ₐ[K] A) (hx : IsUnit (x g)) (j : A →ₐ[K] B)
    {n : ℕ} (hn : 0 < n) (b : MvPolynomial ι A) :
    coefficientJetMap j x n (awayPointedJetEquiv g c hc x hx hn (Ideal.Quotient.mk _ b)) =
      awayPointedJetEquiv g c hc (j.comp x) (hx.map j) hn
        (Ideal.Quotient.mk _ (MvPolynomial.map j.toRingHom b)) := by
  have he := awayJetEquiv_natural g x hx j hn
    (awayPointedJetEquiv g c hc x hx hn (Ideal.Quotient.mk _ b))
  change (Ideal.quotientEquivAlgOfEq K _)
    (coefficientJetMap j (awaySection g x hx) n
      (awayJetEquiv g x hx hn ((awayJetEquiv g x hx hn).symm
        (pointedJetEquiv c (awaySection g x hx) hc hn (Ideal.Quotient.mk _ b))))) =
      awayJetEquiv g (j.comp x) (hx.map j) hn
        (coefficientJetMap j x n (awayPointedJetEquiv g c hc x hx hn (Ideal.Quotient.mk _ b))) at he
  rw [AlgEquiv.apply_symm_apply, pointedJetEquiv_natural] at he
  have h := pointedJetEquiv_congr c hc (awaySection_natural g x hx j) hn
    (Ideal.Quotient.mk _ (MvPolynomial.map j.toRingHom b))
  have hh := he.symm.trans h
  have hr := congrArg (awayJetEquiv g (j.comp x) (hx.map j) hn).symm hh
  rwa [AlgEquiv.symm_apply_apply] at hr

end HilbertQuarter.SmoothJets
