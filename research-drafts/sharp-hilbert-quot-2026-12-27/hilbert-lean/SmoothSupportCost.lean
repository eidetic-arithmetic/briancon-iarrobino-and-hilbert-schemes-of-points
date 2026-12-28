import SmoothSchemeJets
import FieldPointDimension
import ParameterField
import Mathlib.RingTheory.Etale.Field

open scoped TensorProduct Cardinal
open Algebra

namespace HilbertQuarter.SmoothJets

private theorem algebraic_of_etale_point {P E S F : Type} [CommRing P] [Field E] [CommRing S]
    [Field F] [Algebra P S] [Algebra P E] [Algebra P F] [Algebra E F] [IsScalarTower P E F]
    [Algebra.Etale P S] (gp : S →ₐ[P] F) (x : S) : IsAlgebraic E (gp x) := by
  let ψ : E ⊗[P] S →ₐ[E] F :=
    Algebra.TensorProduct.lift (R := P) (A := E) (Algebra.ofId E F) gp (fun _ _ => .all ..)
  let : Module.Finite E (E ⊗[P] S) := Algebra.FormallyUnramified.finite_of_free E _
  have h : IsAlgebraic E ((1 : E) ⊗ₜ[P] x) := IsAlgebraic.of_finite E _
  simpa [ψ] using h.algHom ψ

variable {K S F : Type} [Field K] [CommRing S] [Field F] [Algebra K S] [Algebra K F]

/-- If the polynomial coordinates of an étale chart point belong to an intermediate
field, all remaining coordinates of that point are algebraic over that field. -/
theorem etale_point_algebraic_over {r : ℕ} (E : IntermediateField K F)
    (c : MvPolynomial (Fin r) K →ₐ[K] S) (hc : c.Etale)
    (g : S →ₐ[K] F) (h : ∀ i, g (c (MvPolynomial.X i)) ∈ E) (x : S) :
    IsAlgebraic E (g x) := by
  let P := MvPolynomial (Fin r) K
  let : Algebra P S := c.toRingHom.toAlgebra
  let : Algebra.Etale P S := hc.toAlgebra
  let a : P →ₐ[K] F := g.comp c
  let b : P →ₐ[K] E := MvPolynomial.aeval (fun i : Fin r => ⟨_,h i⟩)
  let : Algebra P E := b.toRingHom.toAlgebra
  let : Algebra P F := a.toRingHom.toAlgebra
  have hb : E.val.comp b = a := by
    apply MvPolynomial.algHom_ext
    intro i
    change (b (MvPolynomial.X i) : F) = g (c (MvPolynomial.X i))
    rw [show b (MvPolynomial.X i) = ⟨_,h i⟩ from MvPolynomial.aeval_X _ i]
  let : IsScalarTower P E F := IsScalarTower.of_algebraMap_eq fun t =>
    (AlgHom.congr_fun hb t).symm
  let gp : S →ₐ[P] F := ⟨g.toRingHom,fun _ => rfl⟩
  exact algebraic_of_etale_point gp x

/-- A point in standard smooth relative dimension `r` has at most `r`
transcendental parameters. -/
theorem standardSmooth_point_cost (r : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension r K S]
    (g : S →ₐ[K] F) : trdeg K g.range ≤ (r : Cardinal) := by
  obtain ⟨c,hc⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial r K S
  let t : Fin r → F := fun i => g (c (MvPolynomial.X i))
  let E := Parameters.generated K t
  let C := algebraicClosure E F
  have hsub : g.range ≤ C.toSubalgebra.restrictScalars K := by
    rintro _ ⟨x,rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (etale_point_algebraic_over E c hc g (Parameters.mem K t) x)
  calc
    trdeg K g.range ≤ trdeg K C :=
      trdeg_le_of_injective (Subalgebra.inclusion hsub) (Subalgebra.inclusion_injective hsub)
    _ = trdeg K E := by rw [← trdeg_add_eq K E (A := C), trdeg_eq_zero (R := E), add_zero]
    _ = Parameters.count K t := (Parameters.field_count K t).symm
    _ ≤ (r : Cardinal) := by simpa using Parameters.bound K t

/-- A joint field of definition of finitely many support points in standard smooth
charts has at most `r` parameters per point, including across different charts. -/
theorem joint_support_field {I : Type} [Fintype I] {r : ℕ}
    (S : I → Type) [∀ i, CommRing (S i)] [∀ i, Algebra K (S i)]
    [∀ i, Algebra.IsStandardSmoothOfRelativeDimension r K (S i)]
    (g : ∀ i, S i →ₐ[K] F) :
    ∃ E : IntermediateField K F, trdeg K E ≤ (r * Fintype.card I : ℕ) ∧
      ∀ i x, g i x ∈ E := by
  classical
  choose c hc using fun i =>
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial r K (S i)
  let t : I × Fin r → F := fun p => g p.1 (c p.1 (MvPolynomial.X p.2))
  let D := Parameters.generated K t
  let E := algebraicClosure D F
  refine ⟨E.restrictScalars K, ?_, ?_⟩
  · change trdeg K E ≤ _
    rw [← trdeg_add_eq K D (A := E), trdeg_eq_zero (R := D), add_zero,
      ← Parameters.field_count K t]
    simpa [Nat.mul_comm] using Parameters.bound K t
  · intro i x
    exact mem_algebraicClosure_iff.mpr
      (etale_point_algebraic_over D (c i) (hc i) (g i)
        (fun j => Parameters.mem K t (i,j)) x)

open AlgebraicGeometry CategoryTheory FieldPointDimension AffineTest in
/-- Any finite family of field-valued points of a smooth scheme of relative dimension
`r` descends simultaneously to one intermediate field, with at most `r` parameters
per point. The points need not lie in a common affine open. -/
theorem smooth_support_descends {X : AlgebraicGeometry.Scheme.{0}} (f : X ⟶ affine K)
    (r : ℕ) [SmoothOfRelativeDimension r f] {I : Type} [Fintype I]
    (z : I → FieldPointDimension.Points f F) :
    ∃ E : IntermediateField K F, trdeg K E ≤ (r * Fintype.card I : ℕ) ∧
      ∀ i, ∃ q : FieldPointDimension.Points f E, changeField E.val q = z i := by
  let : Smooth f := SmoothOfRelativeDimension.smooth r f
  let D := ofLocallyOfFiniteType f
  have hchoose (i : I) :
      ∃ U : D.I, (D.scalar U).IsStandardSmoothOfRelativeDimension r ∧
        ∃ g : letI := D.chartAlgebra U; D.ring U →ₐ[K] F, D.realize U g = z i := by
    let x := (z i).val (default : affine F)
    obtain ⟨U,_,V,hV,hx,hVU,h⟩ :=
      SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := r) (f := f) x
    have htop : U = ⊤ := top_le_iff.mp (by
      intro t _
      have he : t = f x := Subsingleton.elim _ _
      simpa [he] using hVU hx)
    subst U
    let V' : D.I := ⟨V,hV⟩
    have hΓ := RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
    refine ⟨V', (show _ from h.comp hΓ), D.factor_in V' (z i) ?_⟩
    exact ⟨hV.primeIdealOf ⟨x,hx⟩,hV.fromSpec_primeIdealOf ⟨x,hx⟩⟩
  choose U hU g hg using hchoose
  let : ∀ i, Algebra K (D.ring (U i)) := fun i => D.chartAlgebra (U i)
  let : ∀ i, Algebra.IsStandardSmoothOfRelativeDimension r K (D.ring (U i)) :=
    fun i => (hU i).toAlgebra
  obtain ⟨E,hE,hmem⟩ := joint_support_field (r := r) (fun i => D.ring (U i)) g
  refine ⟨E,hE,fun i => ?_⟩
  let q := (g i).codRestrict E.toSubalgebra (hmem i)
  refine ⟨D.realize (U i) q, ?_⟩
  rw [D.changeField_realize]
  exact hg i

end HilbertQuarter.SmoothJets
