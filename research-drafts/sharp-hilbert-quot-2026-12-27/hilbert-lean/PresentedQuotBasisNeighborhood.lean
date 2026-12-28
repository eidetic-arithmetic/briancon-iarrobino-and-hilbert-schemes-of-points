import AffineQuotFiberBasis
import PresentedQuotRechart
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi

noncomputable section
open scoped Classical TensorProduct

namespace HilbertQuarter.QuotScheme

open Algebra AffineSheafQuotient ChartPoints ChartRing Jets Monomial Overlap PolyModule

variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    {m e n : ℕ} (ρ : Pol A m →ₐ[A] Module.End A V) (v : Fin e → V)

section ScalarChange

variable (B : Type) [CommRing B] [Algebra A B]

/-- Extend the commuting polynomial action to a new coefficient algebra. -/
def quotientActionBaseChange : Pol B m →ₐ[B] Module.End B (B ⊗[A] V) :=
  let f := (Module.End.baseChangeHom A B V).comp ρ
  PolyModule.rep (fun i => f (MvPolynomial.X i)) fun i j =>
    (Commute.all (MvPolynomial.X i) (MvPolynomial.X j)).map f

theorem quotientActionBaseChange_map (p : Pol A m) :
    quotientActionBaseChange ρ B (MvPolynomial.map (algebraMap A B) p) = (ρ p).baseChange B := by
  let f := (Module.End.baseChangeHom A B V).comp ρ
  let g := ((quotientActionBaseChange ρ B).restrictScalars A).comp
    (MvPolynomial.mapAlgHom (σ := Var m) (Algebra.ofId A B))
  have h : g = f := by
    apply MvPolynomial.algHom_ext
    intro i
    change quotientActionBaseChange ρ B (MvPolynomial.map (algebraMap A B) (MvPolynomial.X i)) =
      f (MvPolynomial.X i)
    rw [MvPolynomial.map_X, quotientActionBaseChange, PolyModule.rep_X]
  exact DFunLike.congr_fun h p

theorem readBaseChange_coeff (u : Free A m e) :
    QuotPrincipal.read (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)
      (Change.coeff (algebraMap A B) u) = (1 : B) ⊗ₜ[A] QuotPrincipal.read ρ v u := by
  change (∑ j, quotientActionBaseChange ρ B (MvPolynomial.map (algebraMap A B) (u j))
    ((1 : B) ⊗ₜ[A] v j)) = _
  simp only [quotientActionBaseChange_map, LinearMap.baseChange_tmul]
  exact (TensorProduct.tmul_sum (1 : B) Finset.univ _).symm

theorem readBaseChange_surjective (h : Function.Surjective (QuotPrincipal.read ρ v)) :
    Function.Surjective
      (QuotPrincipal.read (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)) := by
  let R := QuotPrincipal.read (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨w,hw⟩ := hy
      exact ⟨u+w,by rw [map_add,hu,hw]⟩
  | tmul b x =>
      obtain ⟨u,rfl⟩ := h x
      refine ⟨b • Change.coeff (algebraMap A B) u,?_⟩
      rw [map_smul,readBaseChange_coeff,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

private theorem actionBasisBaseChange (i : Index m e n) :
    (actionBasis i (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)).comp
      (TensorProduct.piScalarRight A B B (Col i.L)).toLinearMap =
        (actionBasis i ρ v).baseChange B := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, LinearMap.baseChange_tmul]
  have h : (fun j : Col i.L => u j • b) = b • (fun j => algebraMap A B (u j)) := by
    funext j
    simp [Algebra.smul_def,mul_comm]
  rw [h,map_smul]
  unfold actionBasis
  simp only [LinearMap.comp_apply]
  rw [← Change.coeff_section, readBaseChange_coeff,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

end ScalarChange

/-- A finite projective polynomial quotient of constant rank admits a
short word basis on a principal neighborhood of every coefficient prime.
The basis consists of the images of the original words. -/
theorem exists_short_principal_word_basis [Module.Finite A V] [Module.Projective A V]
    (h : Function.Surjective (QuotPrincipal.read ρ v))
    (hrank : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] V) = n)
    (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ i : Index m e n, Coverage.Short i.L n ∧
      Function.Bijective (actionBasis i (quotientActionBaseChange ρ (Localization.Away a))
        (fun j => (1 : Localization.Away a) ⊗ₜ[A] v j)) ∧
      ∃ b : Module.Basis (Col i.L) (Localization.Away a) (Localization.Away a ⊗[A] V),
        ∀ x, b x = (1 : Localization.Away a) ⊗ₜ[A] QuotPrincipal.read ρ v (term A x.val) := by
  let κ := p.asIdeal.ResidueField
  obtain ⟨i, hi, hb⟩ := exists_short_actionBasis (quotientActionBaseChange ρ κ)
    (fun j => (1 : κ) ⊗ₜ[A] v j) (readBaseChange_surjective ρ v κ h) (hrank p)
  have hs : Function.Surjective ((actionBasis i ρ v).baseChange κ) := by
    rw [← actionBasisBaseChange ρ v κ]
    exact hb.surjective.comp (TensorProduct.piScalarRight A κ κ (Col i.L)).surjective
  have hr (q : PrimeSpectrum A) :
      Module.rankAtStalk (Space i.L A) q = Module.rankAtStalk V q := by
    rw [Module.rankAtStalk_eq, Module.rankAtStalk_eq]
    change Module.finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[A] Space i.L A) =
      Module.finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[A] V)
    rw [(TensorProduct.piScalarRight A q.asIdeal.ResidueField q.asIdeal.ResidueField (Col i.L)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, col_card _ i.h, hrank q]
  obtain ⟨a, ha, hA⟩ := exists_away_bijective_of_residueField p (actionBasis i ρ v) hr hs
  let B := Localization.Away a
  let E := LinearEquiv.ofBijective ((actionBasis i ρ v).baseChange B) hA
  let T := actionBasis i (quotientActionBaseChange ρ B) (fun j => (1 : B) ⊗ₜ[A] v j)
  have hB : Function.Bijective T := by
    apply (Function.Bijective.of_comp_iff T
      (TensorProduct.piScalarRight A B B (Col i.L)).bijective).mp
    change Function.Bijective (T.comp (TensorProduct.piScalarRight A B B (Col i.L)).toLinearMap)
    rw [actionBasisBaseChange]
    exact hA
  refine ⟨a,ha,i,hi,hB,((ChartPoints.basis i.L A).baseChange B).map E,?_⟩
  intro x
  simp only [Module.Basis.map_apply,Module.Basis.baseChange_apply]
  change ((actionBasis i ρ v).baseChange B) ((1 : B) ⊗ₜ[A] ChartPoints.basis i.L A x) = _
  rw [LinearMap.baseChange_tmul]
  change (1 : B) ⊗ₜ[A] QuotPrincipal.read ρ v
    (QuotFunctor.sectionMap i.L A (ChartPoints.basis i.L A x)) = _
  rw [QuotFunctor.sectionMap_basis]

/-- A finite projective quotient of a presented affine algebra is classified
by an actual normalized affine chart on a principal neighborhood of every
coefficient prime. -/
theorem exists_presentedChart_principal [Module.Finite A V] [Module.Projective A V]
    {K : Type} [Field K] [Algebra K A] (J : Ideal (Pol K m))
    (hJ : ∀ r ∈ J, ρ (MvPolynomial.map (algebraMap K A) r) = 0)
    (h : Function.Surjective (QuotPrincipal.read ρ v))
    (hrank : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] V) = n)
    (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ i : Index m e n, Coverage.Short i.L n ∧
      ∃ f : PresentedChart i J →ₐ[K] Localization.Away a,
        presentedPolynomialKernel i J f = QuotPrincipal.actionKernel
          (quotientActionBaseChange ρ (Localization.Away a))
          (fun j => (1 : Localization.Away a) ⊗ₜ[A] v j) := by
  obtain ⟨a,ha,i,hi,hB,_⟩ := exists_short_principal_word_basis ρ v h hrank p
  let B := Localization.Away a
  have hrel (r : Pol K m) (hr : r ∈ J) :
      quotientActionBaseChange ρ B (MvPolynomial.map (algebraMap K B) r) = 0 := by
    rw [IsScalarTower.algebraMap_eq K A B, ← MvPolynomial.map_map,
      quotientActionBaseChange_map, hJ r hr, LinearMap.baseChange_zero]
  obtain ⟨f,hf,_,_⟩ := rechart_presented_action i J _ _ hB hrel
  exact ⟨a,ha,i,hi,f,hf⟩

end HilbertQuarter.QuotScheme
