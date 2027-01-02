import PresentedQuotPrincipalKernel

/-! # The presented Quot map of a punctual chart closure -/

noncomputable section

namespace HilbertQuarter.QuotScheme
open ChartRing Jets Overlap PolyModule QuotFunctor

variable {K F : Type} [Field K] [Field F] [Algebra K F] {m e n : ℕ}
    (i : Index m e n) (J : Ideal (Pol K m))

private theorem defining_false_le_true :
    ChartRing.defining K i.L n false ≤ ChartRing.defining K i.L n true := by
  apply Ideal.span_mono
  rintro f (h | h | ⟨h, _⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · cases h

private def forgetPunctual : R i K false →ₐ[K] R i K true :=
  Ideal.Quotient.factorₐ K (defining_false_le_true i)

private theorem forgetPunctual_kernel {A : Type} [CommRing A] [Algebra K A]
    (f : R i K true →ₐ[K] A) :
    (QuotFunctor.represents i.L K A i.h false (f.comp (forgetPunctual i))).val =
      (QuotFunctor.represents i.L K A i.h true f).val := by
  rw [Change.kernel_formula i.L i.h false, Change.kernel_formula i.L i.h true]
  rfl

/-- A punctual chart's prime evaluation closure maps to the presented
Quot chart if its generic marked kernel contains the prescribed relations.
On every affine test the map has the original normalized polynomial kernel. -/
theorem punctualChartClosure_to_presentedChart
    (ev : R i K true →ₐ[K] F)
    (hJ : ∀ r ∈ J, ∀ j : Fin e,
      MvPolynomial.map (algebraMap K F) r • gen F m e j ∈
        (QuotFunctor.represents i.L K F i.h true ev).val) :
    let P := RingHom.ker ev.toRingHom
    ∃ f : PresentedChart i J →ₐ[K] (R i K true ⧸ P),
      ∀ (A : Type) [CommRing A] [Algebra K A] (j : (R i K true ⧸ P) →ₐ[K] A),
        presentedPolynomialKernel i J (j.comp f) =
          (QuotFunctor.represents i.L K A i.h true (j.comp (Ideal.Quotient.mkₐ K P))).val := by
  let P := RingHom.ker ev.toRingHom
  let π : R i K true →ₐ[K] (R i K true ⧸ P) := Ideal.Quotient.mkₐ K P
  have hrel : relationIdeal i J ≤ RingHom.ker (ev.comp (forgetPunctual i)).toRingHom := by
    rw [relationIdeal_kernel, Overlap.image_alg]
    change ∀ r ∈ J, ∀ j : Fin e, MvPolynomial.map (algebraMap K F) r • gen F m e j ∈
      (QuotFunctor.represents i.L K F i.h false (ev.comp (forgetPunctual i))).val
    rw [forgetPunctual_kernel]
    exact hJ
  let f : PresentedChart i J →ₐ[K] (R i K true ⧸ P) :=
    Ideal.Quotient.liftₐ _ (π.comp (forgetPunctual i)) (fun r hr =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hrel hr))
  refine ⟨f, ?_⟩
  intro A _ _ j
  change (QuotFunctor.represents i.L K A i.h false
    ((j.comp π).comp (forgetPunctual i))).val = _
  exact forgetPunctual_kernel i (j.comp π)

end HilbertQuarter.QuotScheme
