import PresentedQuotRechart

/-! # Representation by the actual normalized localized kernels -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor QuotPrincipal

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m e n : ℕ} (i : Index m e n) (J : Ideal (Pol K m)) (g : Pol K m)

local notation "T" => LocalizedTest J g A

private abbrev localMultiplication (N : Submodule T (Fin e → T)) :
    T →ₐ[A] Module.End A ((Fin e → T) ⧸ N) := Algebra.lsmul (A := T) A A _

private def localGenerators (N : Submodule T (Fin e → T)) :
    Fin e → ((Fin e → T) ⧸ N) := fun j => N.mkQ (Pi.single j 1)

private theorem local_read (N : Submodule T (Fin e → T)) (w : Fin e → T) :
    QuotPrincipal.read (localMultiplication J g N) (localGenerators J g N) w = N.mkQ w := by
  change (∑ j, w j • N.mkQ (Pi.single j 1)) = N.mkQ w
  simp only [← map_smul,← map_sum]
  have he : (∑ j, w j • Pi.single j 1) = w := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using (Pi.basisFun T (Fin e)).sum_repr w
  exact congrArg N.mkQ he

/-- The original word vectors in a quotient over the localized ambient
algebra. The chosen normalized terms may be tested on this map. -/
def localizedBasisMap (N : Submodule T (Fin e → T)) :
    Space i.L A →ₗ[A] ((Fin e → T) ⧸ N) :=
  actionBasis i ((localMultiplication J g N).comp (localizedPolynomialMap J g)) (localGenerators J g N)

@[simp] theorem localizedBasisMap_apply (N : Submodule T (Fin e → T)) (u : Space i.L A) :
    localizedBasisMap i J g N u =
      N.mkQ (QuotPrincipal.vectors (localizedPolynomialMap J g) (sectionMap i.L A u)) := by
  exact (QuotPrincipal.read_vectors _ _ _ _ rfl _).symm.trans (local_read J g N _)

private theorem supportedBasis_bijective (p : PresentedChart i J →ₐ[K] A)
    (hp : IsUnit (p (principalSupportDet i J g))) :
    Function.Bijective (localizedBasisMap i J g (supportedKernel i J g p hp)) := by
  let E := supportedQuotientEquiv i J g p hp
  have h : E ∘ localizedBasisMap i J g (supportedKernel i J g p hp) = id := by
    funext u
    rw [Function.comp_apply,localizedBasisMap_apply]
    exact supportedQuotientEquiv_basis i J g p hp u
  exact E.bijective.of_comp_iff' _ |>.mp (h ▸ Function.bijective_id)

/-- Every actual normalized quotient on the localized ambient algebra
comes from a point of the original principal support open. -/
theorem exists_supportedKernel_eq (N : Submodule T (Fin e → T))
    (hN : Function.Bijective (localizedBasisMap i J g N)) :
    ∃ (p : PresentedChart i J →ₐ[K] A) (hp : IsUnit (p (principalSupportDet i J g))),
      supportedKernel i J g p hp = N := by
  let R := localMultiplication J g N
  let ρ := R.comp (localizedPolynomialMap J g)
  let v := localGenerators J g N
  let c := LinearEquiv.ofBijective (localizedBasisMap i J g N) hN
  have hJ (a : Pol K m) (ha : a ∈ J) : ρ (MvPolynomial.map (algebraMap K A) a) = 0 := by
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap K A)) ha)
    change R (algebraMap (PresentedTest (A := A) J) T (Ideal.Quotient.mk _
      (MvPolynomial.map (algebraMap K A) a))) = 0
    rw [hm,map_zero,map_zero]
  obtain ⟨p,_,hρ,hgen⟩ := rechart_presented_action i J ρ v hN hJ
  let σ : T →ₐ[A] Module.End A (Space i.L A) := (c.symm.conjAlgEquiv A).toAlgHom.comp R
  have hσ (r : T) (u : Space i.L A) : c (σ r u) = R r (c u) := c.apply_symm_apply _
  have hσbase (a : PresentedTest (A := A) J) :
      σ (algebraMap (PresentedTest (A := A) J) T a) = presentedAction i J p a := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply LinearMap.ext
    intro u
    exact c.injective ((hσ _ u).trans (hρ r u).symm)
  have hp := (principalSupport_extends_iff i J p g).mpr ⟨σ,hσbase⟩
  have hσeq : supportedAction i J g p hp = σ := QuotPrincipal.extendAction_unique _ fun a =>
    (supportedAction_algebraMap i J g p hp a).trans (hσbase a).symm
  refine ⟨p,hp,?_⟩
  unfold supportedKernel
  rw [hσeq]
  ext a
  rw [mem_actionKernel,← c.injective.eq_iff,map_zero]
  have hread : c (QuotPrincipal.read σ (presentedGenerators i J p) a) = N.mkQ a := by
    have he := local_read J g N a
    change (∑ j, R (a j) (v j)) = N.mkQ a at he
    change c (∑ j, σ (a j) (presentedGenerators i J p j)) = _
    have hg (j : Fin e) : c (presentedGenerators i J p j) = v j := hgen j
    simpa only [map_sum,hσ,hg] using he
  rw [hread]
  exact Submodule.Quotient.mk_eq_zero N

/-- The actual principal open represents normalized stable kernels over
the localized coordinate algebra on all test commutative algebras. -/
def principalSupportKernels :
    (Localization.Away (principalSupportDet i J g) →ₐ[K] A) ≃
      {N : Submodule T (Fin e → T) // Function.Bijective (localizedBasisMap i J g N)} :=
  (principalSupportPoints i J g).trans (Equiv.ofBijective
    (fun p => ⟨supportedKernel i J g p.val p.property,supportedBasis_bijective i J g p.val p.property⟩) (by
      constructor
      · intro p q h
        apply Subtype.ext
        apply (presentedBasisChart (A := A) J i).injective
        apply Subtype.ext
        apply Subtype.ext
        ext a
        change a ∈ presentedPolynomialKernel i J p.val ↔ a ∈ presentedPolynomialKernel i J q.val
        rw [← supportedKernel_polynomial_mem i J g p.val p.property,
          ← supportedKernel_polynomial_mem i J g q.val q.property]
        exact iff_of_eq (congrArg (fun N => QuotPrincipal.vectors (localizedPolynomialMap J g) a ∈ N.val) h)
      · intro q
        obtain ⟨p,hp,he⟩ := exists_supportedKernel_eq i J g q.val q.property
        exact ⟨⟨p,hp⟩,Subtype.ext he⟩))

/-- The represented localized kernels extend by their coefficient span
under any morphism of test algebras. -/
theorem principalSupportKernels_natural
    (p : Localization.Away (principalSupportDet i J g) →ₐ[K] A) (j : A →ₐ[K] B) :
    (principalSupportKernels i J g (j.comp p)).val =
      Submodule.span (LocalizedTest J g B) (localizedCoefficientVector J g j ''
        ((principalSupportKernels i J g p).val : Set (Fin e → LocalizedTest J g A))) :=
  supportedKernel_natural i J g (principalSupportPoints i J g p).val
    (principalSupportPoints i J g p).property j

end HilbertQuarter.QuotScheme
