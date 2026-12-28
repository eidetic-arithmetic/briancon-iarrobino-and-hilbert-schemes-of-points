import PresentedQuotientEquations

/-! # Presented Quot charts over affine test algebras -/
noncomputable section
namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (J : Ideal (Pol K m)) (i : Index m e n)

private def equationsEquiv :
    ((presentedConditions J).A i →ₐ[K] A) ≃
      {f : R i K false →ₐ[K] A // relationIdeal i J ≤ RingHom.ker f.toRingHom} where
  toFun g :=
    ⟨g.comp (Ideal.Quotient.mkₐ K (relationIdeal i J)), fun x hx => by
      change g (Ideal.Quotient.mk (relationIdeal i J) x) = 0
      exact (congrArg g (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero g)⟩
  invFun f := Ideal.Quotient.liftₐ (relationIdeal i J) f.val (fun _ hx => f.property hx)
  left_inv g := by
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  right_inv f := by
    apply Subtype.ext
    exact AlgHom.ext fun _ => rfl

/-- Each patch represents the stable kernels with its specified term
basis and ambient polynomial relations over arbitrary test algebras. -/
def presentedBasisChart :
    ((presentedConditions J).A i →ₐ[K] A) ≃
      {N : {N : Kernel A m e // InChart i.L n false N} //
        ∀ g ∈ J, ∀ j : Fin e,
          MvPolynomial.map (algebraMap K A) g • PolyModule.gen A m e j ∈ N.val} :=
  (equationsEquiv J i).trans ((QuotFunctor.represents i.L K A i.h false).subtypeEquiv fun f => by
    rw [relationIdeal_kernel, Overlap.image_alg])

end HilbertQuarter.QuotScheme
