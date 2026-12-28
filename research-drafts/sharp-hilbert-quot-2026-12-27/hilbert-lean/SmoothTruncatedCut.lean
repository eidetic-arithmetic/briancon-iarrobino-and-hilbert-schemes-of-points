import PresentedQuotientEquations
import MeshAffineBounds
import SmoothAffineDescent

open AlgebraicGeometry

noncomputable section
namespace HilbertQuarter.QuotScheme

open Overlap PolyModule QuotFunctor ChartRing MatrixChart Jets

variable {K : Type} [Field K] {m e n : ℕ}

/-- Strengthening the polynomial relations makes a quotient of every chart ring. -/
theorem relationIdeal_mono (i : Index m e n) {J J' : Ideal (Pol K m)} (h : J ≤ J') :
    relationIdeal i J ≤ relationIdeal i J' := by
  apply Ideal.span_mono
  rintro _ ⟨p,hp,j,b,rfl⟩
  exact ⟨p,h hp,j,b,rfl⟩

/-- Scheme dimension is monotone under strengthening the defining affine relations. -/
theorem presented_cut_mono {J J' : Ideal (Pol K m)} (h : J ≤ J') :
    topologicalKrullDim (presentedConditions (e := e) (n := n) J').cutScheme ≤
      topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme := by
  rw [(presentedConditions (e := e) (n := n) J').cutPresentation.dim_eq,
    (presentedConditions (e := e) (n := n) J).cutPresentation.dim_eq]
  refine iSup_le fun i => le_iSup_of_le i ?_
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (relationIdeal_mono i h))
    (Ideal.Quotient.factor_surjective _)

private theorem map_maximal (A : Type) [CommRing A] (φ : K →+* A) :
    (maximal K m).map (MvPolynomial.map φ) = maximal A m := by
  unfold maximal
  rw [Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(MvPolynomial.map_X φ i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,MvPolynomial.map_X φ i⟩

private theorem defining_false_le_true (i : Index m e n) :
    ChartRing.defining K i.L n false ≤ ChartRing.defining K i.L n true := by
  apply Ideal.span_mono
  rintro f (h|h|⟨h,_⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · cases h

private def factorPunctual (i : Index m e n) : R i K false →ₐ[K] R i K true :=
  Ideal.Quotient.factorₐ K (defining_false_le_true i)

private theorem obj_factorPunctual (i : Index m e n) :
    obj i (factorPunctual i : R i K false →ₐ[K] R i K true) =
      obj i (AlgHom.id K (R i K true)) := by
  change (QuotFunctor.represents i.L K (R i K true) i.h false (factorPunctual i)).val =
    (QuotFunctor.represents i.L K (R i K true) i.h true (AlgHom.id K (R i K true))).val
  rw [Change.kernel_formula i.L i.h false, Change.kernel_formula i.L i.h true]
  rfl

/-- The existing punctual chart receives a surjective map from the cut
by the coordinate ideal raised to the length. -/
private def cutToPunctual (i : Index m e n) :
    (presentedConditions (e := e) (n := n) (maximal K m ^ n)).A i →ₐ[K] R i K true :=
  Ideal.Quotient.liftₐ _ (factorPunctual i) (by
    have hr : relationIdeal i (maximal K m ^ n) ≤ RingHom.ker (factorPunctual i).toRingHom := by
      rw [relationIdeal_kernel, Overlap.image_alg, obj_factorPunctual]
      intro g hg j
      let f := AlgHom.id K (R i K true)
      apply ((QuotFunctor.represents i.L K (R i K true) i.h true f).property.2 rfl)
      apply Submodule.smul_mem_smul _ trivial
      have hm := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap K (R i K true))) hg
      rwa [Ideal.map_pow, map_maximal] at hm
    exact fun p hp => RingHom.mem_ker.mp (hr hp))

private theorem cutToPunctual_surjective (i : Index m e n) :
    Function.Surjective (cutToPunctual (K := K) i) := by
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ z),rfl⟩

/-- The truncated-polynomial affine quotient atlas contains the verified
punctual dimension, chart by chart. -/
theorem punctual_le_presented :
    topologicalKrullDim (scheme K true m e n) ≤
      topologicalKrullDim (presentedConditions (e := e) (n := n) (maximal K m ^ n)).cutScheme := by
  change topologicalKrullDim (atlas K true m e n).glue.glued ≤ _
  rw [(atlas K true m e n).dim_glue,
    (presentedConditions (e := e) (n := n) (maximal K m ^ n)).cutPresentation.dim_eq]
  refine iSup_le fun i => le_iSup_of_le i ?_
  change topologicalKrullDim (PrimeSpectrum (R i K true)) ≤
    ringKrullDim ((presentedConditions (e := e) (n := n) (maximal K m ^ n)).A i)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact ringKrullDim_le_of_surjective (cutToPunctual (K := K) i).toRingHom
    (cutToPunctual_surjective i)

end HilbertQuarter.QuotScheme

namespace HilbertQuarter.SmoothJets

open PolyModule Monomial

variable {K : Type} [Field K] {a m : ℕ}

/-- The polynomial ideal of the finite neighborhood of a rational point. -/
def rationalJetCut (J : Ideal (Pol K a)) (s : (Pol K a ⧸ J) →ₐ[K] K) (n : ℕ) :
    Ideal (Pol K a) :=
  (RingHom.ker s.toRingHom ^ n).comap (Ideal.Quotient.mk J)

theorem rationalJetCut_le {J : Ideal (Pol K a)} (s : (Pol K a ⧸ J) →ₐ[K] K) (n : ℕ) :
    J ≤ rationalJetCut J s n := by
  intro f hf
  change Ideal.Quotient.mk J f ∈ RingHom.ker s.toRingHom ^ n
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
  exact Submodule.zero_mem _

/-- Cutting the original affine presentation at the power of the point ideal
is the same as taking the finite jet of that point in the affine algebra. -/
noncomputable def presentedJetEquiv (J : Ideal (Pol K a)) (s : (Pol K a ⧸ J) →ₐ[K] K) (n : ℕ) :
    (Pol K a ⧸ rationalJetCut J s n) ≃ₐ[K] Jet s n := by
  let p := (Ideal.Quotient.mkₐ K (RingHom.ker s.toRingHom ^ n)).comp (Ideal.Quotient.mkₐ K J)
  have h : RingHom.ker p.toRingHom = rationalJetCut J s n := by
    change RingHom.ker ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk J)) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    rfl
  exact (Ideal.quotientEquivAlgOfEq K h.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := p)
      ((Ideal.Quotient.mkₐ_surjective K _).comp (Ideal.Quotient.mkₐ_surjective K J)))

private def renameTrunc {ι ι' : Type} (u : ι ≃ ι') (n : ℕ) :
    (MvPolynomial ι K ⧸ MvPolynomial.idealOfVars ι K ^ n) ≃ₐ[K]
      (MvPolynomial ι' K ⧸ MvPolynomial.idealOfVars ι' K ^ n) := by
  let E := MvPolynomial.renameEquiv K u
  refine Ideal.quotientEquivAlg _ _ E ?_
  change _ = Ideal.map E.toRingHom _
  rw [Ideal.map_pow]
  congr 1
  rw [MvPolynomial.idealOfVars, MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨_,⟨u.symm j,rfl⟩,?_⟩
    change E (MvPolynomial.X (u.symm j)) = MvPolynomial.X j
    simp [E]
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨u i,by change _ = E _; simp [E]⟩

/-- The finite neighborhood of the rational point has the same coefficient
algebra as the polynomial truncation in the smooth relative dimension. -/
theorem presentedSmoothJet {J : Ideal (Pol K a)}
    [Algebra.IsStandardSmoothOfRelativeDimension (m+1) K (Pol K a ⧸ J)]
    (s : (Pol K a ⧸ J) →ₐ[K] K) {n : ℕ} (hn : 0 < n) :
    Nonempty ((Pol K a ⧸ rationalJetCut J s n) ≃ₐ[K] (Pol K m ⧸ maximal K m ^ n)) := by
  obtain ⟨E⟩ := standardSmooth_jet (m+1) s hn
  let : Fintype (Var m) := ChartRing.varType m
  let u : Fin (m+1) ≃ Var m := (Fintype.equivFinOfCardEq (ChartRing.var_card m)).symm
  exact ⟨(presentedJetEquiv J s n).trans (E.trans (renameTrunc u n))⟩

end HilbertQuarter.SmoothJets
