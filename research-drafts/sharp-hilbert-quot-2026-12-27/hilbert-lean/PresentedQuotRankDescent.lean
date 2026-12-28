import PresentedQuotAffineReconstruction
import PrincipalBasisDescent
import PresentedQuotKernelDescent

/-! # The quotient module reconstructed from normalized principal kernels -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory

namespace HilbertQuarter.QuotScheme

open ChartPoints ChartRing Jets Overlap PolyModule QuotFunctor PrincipalKernelDescent

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {m e : ℕ}
    (W : Kernel A m e)

abbrev quotientAction : Pol A m →ₐ[A] Module.End A (Target W) :=
  Algebra.lsmul (A := Pol A m) A A _

abbrev quotientGenerators : Fin e → Target W := fun j => W.mkQ (gen A m e j)

theorem quotientRead (u : Free A m e) :
    QuotPrincipal.read (quotientAction W) (quotientGenerators W) u = W.mkQ u := by
  change (∑ j, u j • W.mkQ (gen A m e j)) = _
  simp only [← map_smul,← map_sum]
  exact congrArg W.mkQ ((gen A m e).sum_repr u)

/-- The quotient by the extended stable kernel is scalar extension of the
original marked quotient module. -/
def quotientKernelBaseChange :
    Target (Change.extend (algebraMap A B) W) ≃ₗ[B] (B ⊗[A] Target W) := by
  let ρ := quotientAction W
  let v := quotientGenerators W
  have h : Function.Surjective (QuotPrincipal.read ρ v) := by
    intro q
    obtain ⟨u,hu⟩ := W.mkQ_surjective q
    exact ⟨u,(quotientRead W u).trans hu⟩
  let q := QuotPrincipal.read (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)
  let N := Change.extend (algebraMap A B) W
  have hW : QuotPrincipal.actionKernel ρ v = W := by
    ext u
    exact (QuotPrincipal.mem_actionKernel ρ v u).trans
      ((Iff.of_eq (congrArg (· = 0) (quotientRead W u))).trans (Submodule.Quotient.mk_eq_zero W))
  have hN := quotientActionKernel_baseChange (B := B) ρ v h
  rw [hW] at hN
  have hker : N.restrictScalars B = q.ker := by
    rw [show N = _ from hN.symm]
    rfl
  exact ((Submodule.Quotient.restrictScalarsEquiv B N).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans
    (q.quotKerEquivOfSurjective (readBaseChange_surjective ρ v B h))

variable {I : Type} {K : Type} [Field K] [Algebra K A] {n : ℕ}
    (J : Ideal (Pol K m)) (s : I → A) (i : I → Index m e n)
    (f : ∀ x, PresentedChart (i x) J →ₐ[K] coefficientPatch s x)

/-- The normalized basis transports from a principal test chart to the
corresponding localization of the global quotient module. -/
def reconstructedPrincipalBasis (x : I)
    (h : Change.extend (algebraMap A (coefficientPatch s x)) W =
      presentedPolynomialKernel (i x) J (f x)) :
    Module.Basis (Fin n) (Localization.Away (s x)) (LocalizedModule.Away (s x) (Target W)) := by
  let B := coefficientPatch s x
  let V := presentedPolynomialKernel (i x) J (f x)
  have hV : InChart (i x).L n false V := ((presentedBasisChart J (i x)) (f x)).val.property
  let ek := Submodule.quotEquivOfEq _ _ h.symm
  let E := (LinearEquiv.ofBijective (basisMap (i x).L V) hV.1).trans
    (ek.restrictScalars B)
  let L := (quotientKernelBaseChange (B := B) W).trans
    (LocalizedModule.equivTensorProduct (Submonoid.powers (s x)) (Target W)).symm
  exact ((ChartPoints.basis (i x).L B).map (E.trans L)).reindex
    (Fintype.equivFinOfCardEq (col_card _ (i x).h))

/-- A marked kernel with normalized principal charts over a covering
family defines a finite projective quotient of constant rank. -/
theorem reconstructedQuotient_rank (hs : Ideal.span (Set.range s) = ⊤)
    (h : ∀ x, Change.extend (algebraMap A (coefficientPatch s x)) W =
      presentedPolynomialKernel (i x) J (f x)) :
    Module.Finite A (Target W) ∧ Module.Projective A (Target W) ∧
      ∀ p : PrimeSpectrum A,
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] Target W) = n :=
  finite_projective_rank_of_principal_bases s n hs
    (fun x => reconstructedPrincipalBasis W J s i f x (h x))

/-- The ambient polynomial relations hold in a kernel reconstructed from
normalized principal charts on the test scheme. -/
theorem reconstructedKernel_relations (hs : Ideal.span (Set.range s) = ⊤)
    (h : ∀ x, Change.extend (algebraMap A (coefficientPatch s x)) W =
      presentedPolynomialKernel (i x) J (f x)) :
    ∀ g ∈ J, ∀ j : Fin e, MvPolynomial.map (algebraMap K A) g • gen A m e j ∈ W := by
  intro g hg j
  apply mem_polynomialKernel_of_principal s hs W
  intro x
  rw [h x, Change.smul_poly, Change.coeff_gen, MvPolynomial.map_map]
  simpa only [IsScalarTower.algebraMap_eq K A (coefficientPatch s x)] using
    ((presentedBasisChart J (i x)) (f x)).property g hg j

/-- An affine test map of the presented scheme gives a marked polynomial
quotient satisfying the ambient equations, finite projective of fiber rank
`n`, with its normalized chart factorizations on a principal cover. -/
theorem exists_presentedAffineQuotient
    (q : AffineTest.affine A ⟶ (presentedConditions (e := e) (n := n) J).cutScheme)
    (hq : q ≫ (presentedConditions J).cutBase = AffineTest.spec (algebraMap K A)) :
    ∃ W : Kernel A m e,
      (∀ r ∈ J, ∀ j : Fin e, MvPolynomial.map (algebraMap K A) r • gen A m e j ∈ W) ∧
      Module.Finite A (Target W) ∧ Module.Projective A (Target W) ∧
      (∀ p : PrimeSpectrum A,
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] Target W) = n) ∧
      ∃ (T : Type) (_ : Fintype T) (s : T → A) (i : T → Index m e n)
        (f : ∀ t, PresentedChart (i t) J →ₐ[K] coefficientPatch s t),
        Ideal.span (Set.range s) = ⊤ ∧ ∀ t,
          AffineTest.inclusion (s t) ≫ q = presentedChartMap J (i t) (f t) ∧
          Change.extend (algebraMap A (coefficientPatch s t)) W =
            presentedPolynomialKernel (i t) J (f t) := by
  obtain ⟨T,inst,s,i,f,W,hs,h⟩ := exists_presentedAffineKernel J q hq
  let : Fintype T := inst
  obtain ⟨hfinite,hproj,hrank⟩ := reconstructedQuotient_rank W J s i f hs (fun t => (h t).2)
  exact ⟨W,reconstructedKernel_relations W J s i f hs (fun t => (h t).2),
    hfinite,hproj,hrank,T,inst,s,i,f,hs,h⟩

end HilbertQuarter.QuotScheme
