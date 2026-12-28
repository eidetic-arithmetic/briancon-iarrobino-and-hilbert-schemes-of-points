import PrimaryJetRetention
import PrimaryJetWords

/-! # Recovery of a free intrinsic jet on a specialized primary block -/

noncomputable section
open scoped Classical Pointwise

namespace HilbertQuarter.PrimaryCertificate
open Matrix SmoothJets BasicOpenColumns MvPolynomial

variable {F S M : Type} [Field F] [CommRing S] [Algebra F S]
    [AddCommGroup M] [Module S M] [Module F M] [IsScalarTower F S M]

/-- The intrinsic filtration on a module over the ambient coordinate ring. -/
abbrev depthFiltration (x : S →ₐ[F] F) (d : ℕ) : Submodule S M :=
  (RingHom.ker x.toRingHom ^ d : Ideal S) • (⊤ : Submodule S M)

abbrev depthQuotient (x : S →ₐ[F] F) (d : ℕ) :=
  M ⧸ depthFiltration (M := M) x d

/-- The depth quotient is canonically a module over the corresponding
truncation of the ambient ring. -/
def depthQuotientAction (x : S →ₐ[F] F) (d : ℕ) :
    Jet x d →ₐ[F] Module.End F (depthQuotient (M := M) x d) :=
  Ideal.Quotient.liftₐ _ (Algebra.lsmul F F (A := S) (M := depthQuotient (M := M) x d)) (by
    intro a ha
    ext z
    obtain ⟨z,rfl⟩ := (depthFiltration (M := M) x d).mkQ_surjective z
    change (depthFiltration (M := M) x d).mkQ (a • z) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top))

abbrev depthQuotientModule (x : S →ₐ[F] F) (d : ℕ) :
    Module (Jet x d) (depthQuotient (M := M) x d) :=
  Module.compHom _ (depthQuotientAction (M := M) x d).toRingHom

theorem depthQuotientTower (x : S →ₐ[F] F) (d : ℕ) :
    letI := depthQuotientModule (M := M) x d
    IsScalarTower F (Jet x d) (depthQuotient (M := M) x d) := by
  let _ := depthQuotientModule (M := M) x d
  refine ⟨fun c a z => ?_⟩
  change depthQuotientAction (M := M) x d (c • a) z =
    c • depthQuotientAction (M := M) x d a z
  rw [map_smul]
  rfl

section Matrix

variable {I C V J B : Type} [Fintype V] [Fintype J] [Nonempty J] [Fintype B]
    [Module S (V → F)] [IsScalarTower F S (V → F)]

/-- The retained matrix columns give an actual free intrinsic jet if the
specialized ring is smooth of the same jet dimension. The displayed
cardinality is the only input from that smoothness comparison. -/
theorem free_intrinsic_of_retained_columns (D : Split I C V F)
    (q : MvPolynomial I F →ₐ[F] S) (hq : Function.Surjective q) (x : S →ₐ[F] F)
    (ha : ∀ i z, D.centered i *ᵥ z = (q (X i) - algebraMap F S (x (q (X i)))) • z)
    (d : ℕ) [FiniteDimensional F (Jet x d)] (w : B → List I) (v : J → V → F)
    (hB : Fintype.card B = Module.finrank F (Jet x d))
    (hi : Function.Injective (quotientColumns (depthColumns D d) (retainedColumns D w v))) :
    letI := depthQuotientModule (M := V → F) x d
    ∃ f : (J → Jet x d) →ₗ[Jet x d] depthQuotient (M := V → F) x d,
      Function.Injective f := by
  let _ := depthQuotientModule (M := V → F) x d
  let _ := depthQuotientTower (M := V → F) x d
  let W := depthFiltration (M := V → F) x d
  let a (i : I) := q (X i) - algebraMap F S (x (q (X i)))
  let b (k : B) : Jet x d := Ideal.Quotient.mk _ (wordScalar a (w k))
  let z (j : J) : depthQuotient (M := V → F) x d := W.mkQ (v j)
  apply free_of_independent_columns b z hB
  have h := (quotientColumns_injective_iff (depthColumns D d) (retainedColumns D w v)).mp hi
  have hW : Submodule.span F (Set.range (depthColumns D d)) = W.restrictScalars F :=
    span_depthColumns_eq_intrinsic D q hq x ha d
  rw [hW] at h
  let L := Submodule.Quotient.restrictScalarsEquiv F W
  have hL := h.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  convert hL using 1
  funext p
  change b p.2 • z p.1 = W.mkQ (retainedColumns D w v p)
  rw [retainedColumns,wordProduct_action D a ha]
  rfl

omit [Nonempty J] in
/-- Every free intrinsic jet gives a finite list of independent columns
built out of shifted ambient coordinate words. -/
theorem retained_columns_of_free (D : Split I C V F)
    (q : MvPolynomial I F →ₐ[F] S) (hq : Function.Surjective q) (x : S →ₐ[F] F)
    (ha : ∀ i z, D.centered i *ᵥ z = (q (X i) - algebraMap F S (x (q (X i)))) • z)
    (d : ℕ) [FiniteDimensional F (Jet x d)]
    (f : letI := depthQuotientModule (M := V → F) x d
         (J → Jet x d) →ₗ[Jet x d] depthQuotient (M := V → F) x d)
    (hf : Function.Injective f) :
    ∃ (w : Fin (Module.finrank F (Jet x d)) → List I) (v : J → V → F),
      Function.Injective (quotientColumns (depthColumns D d) (retainedColumns D w v)) := by
  let _ := depthQuotientModule (M := V → F) x d
  let _ := depthQuotientTower (M := V → F) x d
  let W := depthFiltration (M := V → F) x d
  let a (i : I) := q (X i) - algebraMap F S (x (q (X i)))
  let u (w : List I) : Jet x d := Ideal.Quotient.mk _ (wordScalar a w)
  have hu : ⊤ ≤ Submodule.span F (Set.range u) := (jet_words_span q hq x d).ge
  let b₀ := Module.Basis.ofSpan hu
  let e := b₀.indexEquiv (Module.finBasis F (Jet x d))
  let b := b₀.reindex e
  have hw₀ (k : Fin (Module.finrank F (Jet x d))) : ∃ w : List I, u w = b k := by
    apply Module.Basis.ofSpan_subset hu
    exact ⟨e.symm k, (b₀.reindex_apply e k).symm⟩
  choose w hw using hw₀
  choose v hv using fun j : J => W.mkQ_surjective (f (Pi.single j 1))
  refine ⟨w,v,(quotientColumns_injective_iff _ _).mpr ?_⟩
  have hW : Submodule.span F (Set.range (depthColumns D d)) = W.restrictScalars F :=
    span_depthColumns_eq_intrinsic D q hq x ha d
  rw [hW]
  let L := Submodule.Quotient.restrictScalarsEquiv F W
  have h₁ := (Pi.basis (fun _ : J => b)).linearIndependent.map' (f.restrictScalars F)
    (LinearMap.ker_eq_bot.mpr hf)
  have h₂ := h₁.comp (Equiv.sigmaEquivProd J (Fin (Module.finrank F (Jet x d)))).symm
    (Equiv.sigmaEquivProd J (Fin (Module.finrank F (Jet x d)))).symm.injective
  have h₃ := h₂.map' L.symm.toLinearMap (LinearMap.ker_eq_bot.mpr L.symm.injective)
  convert h₃ using 1
  funext p
  apply L.injective
  change W.mkQ (retainedColumns D w v p) =
    L (L.symm (f ((Pi.basis (fun _ : J => b)) ⟨p.1,p.2⟩)))
  rw [L.apply_symm_apply]
  rw [Pi.basis_apply, ← hw, retainedColumns, wordProduct_action D a ha]
  have he : (Pi.single p.1 (u (w p.2)) : J → Jet x d) =
      u (w p.2) • (Pi.single p.1 1 : J → Jet x d) := by
    funext j
    by_cases h : j = p.1
    · subst j
      simp only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    · rw [Pi.single_eq_of_ne h,Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero]
  rw [he, f.map_smul, ← hv p.1]
  rfl

end Matrix
end HilbertQuarter.PrimaryCertificate
