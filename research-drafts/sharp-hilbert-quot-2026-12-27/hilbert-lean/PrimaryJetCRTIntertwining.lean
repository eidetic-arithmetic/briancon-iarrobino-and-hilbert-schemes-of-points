import PrimaryJetCRTCertificate

/-! # Transporting an ambient action through the support product -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.PrimaryCertificate
open SmoothJets

variable {F S P M : Type} [Field F] [CommRing S] [Algebra F S] [Fintype P]
    [AddCommGroup M] [Module F M] {e : ℕ}

/-- An ambient action intertwined by a quotient basis is also
intertwined by the product of its actual primary factors. -/
theorem exists_crt_quotient_intertwining (x : P → S →ₐ[F] F) (len : P → ℕ)
    (N : ∀ i, Submodule (S ⧸ localIdeal x len i) (Fin e → S ⧸ localIdeal x len i))
    (hx : Function.Injective x) (W : Submodule S (Fin e → S))
    (hW : glueSupport (localIdeal x len) N = W)
    (action : S →ₐ[F] Module.End F M) (E : M ≃ₗ[F] ((Fin e → S) ⧸ W))
    (hE : ∀ a z, E (action a z) = a • E z) :
    ∃ A : M ≃ₗ[F] (∀ k, LocalPiece x len N k),
      ∀ a z k, A (action a z) k = Ideal.Quotient.mk (localIdeal x len k) a • A z k := by
  let U := Submodule.quotEquivOfEq _ _ hW.symm
  let hJ := pairwise_augmentation_pow x hx len
  let V := glueSupportQuotientEquiv (K := F) (localIdeal x len) hJ N
  let A := E.trans ((U.restrictScalars F).trans V)
  refine ⟨A,?_⟩
  intro a z k
  change V (U (E (action a z))) k = Ideal.Quotient.mk (localIdeal x len k) a • V (U (E z)) k
  rw [hE a z,U.map_smul]
  exact glueSupportQuotientEquiv_smul x len N hJ a (U (E z)) k

end HilbertQuarter.PrimaryCertificate
