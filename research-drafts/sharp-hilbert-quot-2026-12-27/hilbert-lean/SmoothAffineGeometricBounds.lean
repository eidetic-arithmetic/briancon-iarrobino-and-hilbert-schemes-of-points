import SmoothPresentedFieldExtension

/-! # Sharp dimensions for every nonempty smooth presented affine scheme -/

open AlgebraicGeometry
open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

/-- An affine algebra realizing the tensor base change of a smooth affine
scheme has the same relative dimension over the new base. -/
theorem smooth_affine_baseChange {K F S T : Type}
    [CommRing K] [CommRing F] [CommRing S] [CommRing T]
    [Algebra K S] [Algebra K F] [Algebra F T] {r : ℕ}
    (E : F ⊗[K] S ≃ₐ[F] T)
    [hS : SmoothOfRelativeDimension r (Spec.algebraMap K S)] :
    SmoothOfRelativeDimension r (Spec.algebraMap F T) := by
  have h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r) (algebraMap K S) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)
      (φ := CommRingCat.ofHom (algebraMap K S))).mp hS
  have hbase : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension r)
      (algebraMap F (F ⊗[K] S)) :=
    (RingHom.locally_isStableUnderBaseChange
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso
      (RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange r)).tensorProduct F h
  have heq : E.toRingEquiv.toRingHom.comp (algebraMap F (F ⊗[K] S)) = algebraMap F T :=
    RingHom.ext E.commutes
  have htransport := (RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := r))).1
      (algebraMap F (F ⊗[K] S)) E.toRingEquiv hbase
  rw [heq] at htransport
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)
    (φ := CommRingCat.ofHom (algebraMap F T))).mpr htransport

end HilbertQuarter.SmoothJets

namespace HilbertQuarter.QuotScheme

open SmoothJets PolyModule Mesh

/-- Any nonempty smooth affine scheme has the same sharp uniform leading
dimension for its actual presented Quot scheme with a free rank-e bundle.
The lower bound can be obtained at a point over a residue field. -/
theorem smooth_presented_dimension_bounds_nontrivial {r : ℕ} (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ e n : ℕ, 0 < e → C*e ≤ n →
      ∀ (K : Type) [Field K] (a : ℕ) (J : Ideal (Pol K a))
        [Nontrivial (Pol K a ⧸ J)]
        [SmoothOfRelativeDimension r (Spec.algebraMap K (Pol K a ⧸ J))],
        (↑⌈(1-ε)*affineLeadingDimension r e n⌉₊ : WithBot ℕ∞) ≤
          topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ∧
        topologicalKrullDim (presentedConditions (e := e) (n := n) J).cutScheme ≤
          ↑⌊(1+ε)*affineLeadingDimension r e n⌋₊ := by
  obtain ⟨C₁,h₁⟩ := smooth_presented_dimension_bounds hr hε
  obtain ⟨C₂,h₂⟩ := smooth_presented_upper hr hε
  refine ⟨max C₁ C₂,?_⟩
  intro e n he hn K _ a J _ _
  refine ⟨?_,h₂ e n he ((Nat.mul_le_mul_right e (le_max_right C₁ C₂)).trans hn) K a J⟩
  let S := Pol K a ⧸ J
  obtain ⟨M,hM⟩ := Ideal.exists_maximal S
  let F := S ⧸ M
  let : Field F := Ideal.Quotient.field M
  let x : S →ₐ[K] F := Ideal.Quotient.mkₐ K M
  let : SmoothOfRelativeDimension r
      (Spec.algebraMap F (Pol F a ⧸ presentedIdeal (A := F) J)) :=
    smooth_affine_baseChange (presentedBaseChange (A := F) J)
  let xF : (Pol F a ⧸ presentedIdeal (A := F) J) →ₐ[F] F :=
    (relativeAugmentation x).comp (presentedBaseChange (A := F) J).symm.toAlgHom
  exact ((h₁ e n he ((Nat.mul_le_mul_right e (le_max_left C₁ C₂)).trans hn) F a
      (presentedIdeal (A := F) J) xF).1).trans (presented_restrict_field (F := F) J)

end HilbertQuarter.QuotScheme
