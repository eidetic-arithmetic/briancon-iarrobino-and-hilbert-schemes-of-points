import RelativeQuotSupportedAffineFamily

/-! # Extending a marked affine family to the relative ambient scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

namespace HilbertQuarter.RelativeQuotRestriction

/-- A marked quotient over an affine ambient open, finite projective of
constant residue-field rank over the affine test, extends to a relative Quot
family on the separated ambient scheme with the original marking. The
target is carried by the image of the original annihilator support. -/
theorem exists_marked_relativeQuotFamily_on_affine_annihilator {A : Type} [CommRing A]
    {R : CommRingCat.{0}} [Algebra A R] [Algebra.FiniteType A R]
    (V : ModuleCat.{0} R) [Module A V] [IsScalarTower A R V]
    [Module.Finite A V] [Module.Projective A V] (n : ℕ)
    (hrank : ∀ a : PrimeSpectrum A, Module.finrank a.asIdeal.ResidueField
      (a.asIdeal.ResidueField ⊗[A] V) = n)
    {X : Scheme.{0}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A)) [IsSeparated f]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    {E : X.Modules} [E.IsQuasicoherent]
    (hE : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(E, W))
    (p : E.restrict j ⟶ tilde V) [Epi p] :
    let k := annihilatorSupportι V ≫ j
    let Q := (Scheme.Modules.pushforward k).obj (tilde (annihilatorSupportModule V))
    IsClosedImmersion k ∧
      ∃ q : E ⟶ Q, Epi q ∧ IsRelativeQuotFamily f Q n ∧
        ∃ e : Q.restrict j ≅ tilde V, (Scheme.Modules.restrictFunctor j).map q ≫ e.hom = p := by
  obtain ⟨hclosed, _, q, hq, e, he⟩ := exists_marked_affine_annihilator_extension V j f hj p
  let k := annihilatorSupportι V ≫ j
  let L := tilde (annihilatorSupportModule V)
  let M := (Scheme.Modules.pushforward k).obj L
  let C := Set.range k
  have hC := hclosed.isClosedEmbedding.isClosed_range
  have hinside : C ⊆ j.opensRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨annihilatorSupportι V x, rfl⟩
  let U := j.opensRange
  let W : X.Opens := ⟨Cᶜ, hC.isOpen_compl⟩
  have hcover : U ⊔ W = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ C
    · exact Or.inl (hinside hx)
    · exact Or.inr hx
  have hzero : VanishesOn M W :=
    pushforward_vanishesOn_compl_of_range_subset k L C hC le_rfl
  have hzero' : VanishesOn (M.restrict U.ι) (U.ι ⁻¹ᵁ W) := by
    intro S hS
    change Subsingleton Γ(M, U.ι ''ᵁ S)
    exact hzero _ ((U.ι.image_mono hS).trans (U.ι.image_preimage_le W))
  let a := IsOpenImmersion.isoOfRangeEq j U.ι (by rw [← Scheme.Hom.coe_opensRange, U.range_ι])
  have ha : a.inv ≫ j = U.ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  let N := (tilde V).restrict a.inv
  let b : M.restrict U.ι ≅ N :=
    (Scheme.Modules.restrictFunctorCongr ha.symm).app M ≪≫
      (Scheme.Modules.restrictFunctorComp a.inv j).app M ≪≫
        (Scheme.Modules.restrictFunctor a.inv).mapIso e
  let P := (affineOpenPresentation U (isAffineOpen_opensRange j) N).ofIsIso b.inv
  have hQC := pushforward_isQuasicoherent_of_presentation U W (M.restrict U.ι) P hcover hzero'
  let c := restrictPushforwardIsoOfClosedSupport U.ι M C hC
    (by simpa only [U.opensRange_ι] using hinside) hzero
  let _ : M.IsQuasicoherent :=
    (hQC.nonempty_quasicoherentData.some.ofIsIso c.inv).isQuasicoherent
  let _ : Epi q := hq
  have hM (S : X.affineOpens) : Module.Finite Γ(X, S) Γ(M, S) := by
    let _ := hE S
    exact finiteSections_of_quasicoherent_epi q S
  exact ⟨hclosed, q, hq, isRelativeQuotFamily_of_affine_restriction V n hrank j f hj M hM C hC
    hinside hzero e, e, he⟩

/-- A marked quotient over an affine ambient open extends to the relative
ambient scheme with the original marking. -/
theorem exists_marked_relativeQuotFamily_of_affine {A : Type} [CommRing A]
    {R : CommRingCat.{0}} [Algebra A R] [Algebra.FiniteType A R]
    (V : ModuleCat.{0} R) [Module A V] [IsScalarTower A R V]
    [Module.Finite A V] [Module.Projective A V] (n : ℕ)
    (hrank : ∀ a : PrimeSpectrum A, Module.finrank a.asIdeal.ResidueField
      (a.asIdeal.ResidueField ⊗[A] V) = n)
    {X : Scheme.{0}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A)) [IsSeparated f]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A R)))
    {E : X.Modules} [E.IsQuasicoherent]
    (hE : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(E, W))
    (p : E.restrict j ⟶ tilde V) [Epi p] :
    ∃ (Q : X.Modules) (q : E ⟶ Q), Epi q ∧ IsRelativeQuotFamily f Q n ∧
      ∃ e : Q.restrict j ≅ tilde V, (Scheme.Modules.restrictFunctor j).map q ≫ e.hom = p := by
  obtain ⟨_, q, hq, hQ, e, he⟩ :=
    exists_marked_relativeQuotFamily_on_affine_annihilator V n hrank j f hj hE p
  exact ⟨_, q, hq, hQ, e, he⟩

end HilbertQuarter.RelativeQuotRestriction
