import MeshPrimaryDepth
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Bases of the intrinsic jet from words in shifted ambient coordinates -/

noncomputable section
open scoped Classical
open Matrix MvPolynomial

namespace HilbertQuarter.PrimaryCertificate
open SmoothJets

variable {F S I : Type} [Field F] [CommRing S] [Algebra F S]

/-- Words in the images of the variables of any polynomial presentation
span its target over the coefficient field. -/
theorem span_wordScalars (f : MvPolynomial I F →ₐ[F] S) (hf : Function.Surjective f) :
    Submodule.span F (Set.range (fun w : List I => wordScalar (fun i => f (X i)) w)) = ⊤ := by
  let a (i : I) := f (X i)
  let W := Submodule.span F (Set.range (wordScalar a))
  have hmul (i : I) : W ≤ W.comap (Algebra.lmul F S (a i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change a i * wordScalar a w ∈ W
    exact Submodule.subset_span ⟨i :: w,rfl⟩
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨p,rfl⟩ := hf z
  change f p ∈ W
  induction p using MvPolynomial.induction_on with
  | C c =>
      have h₁ : (1 : S) ∈ W := Submodule.subset_span ⟨[],rfl⟩
      rw [← MvPolynomial.algebraMap_eq, f.commutes, ← mul_one (algebraMap F S c),
        ← Algebra.smul_def]
      exact W.smul_mem c h₁
  | add p q hp hq =>
      rw [map_add]
      exact W.add_mem hp hq
  | mul_X p i hp =>
      rw [map_mul,mul_comm]
      exact hmul i hp

/-- At a point of the presented algebra, the words in the shifted
coordinates span every intrinsic jet. Their images include a basis. -/
theorem jet_words_span (q : MvPolynomial I F →ₐ[F] S) (hq : Function.Surjective q)
    (x : S →ₐ[F] F) (d : ℕ) :
    Submodule.span F (Set.range (fun w : List I =>
      Ideal.Quotient.mk (RingHom.ker x.toRingHom ^ d)
        (wordScalar (fun i => q (X i) - algebraMap F S (x (q (X i)))) w))) = ⊤ := by
  let t (i : I) := x (q (X i))
  let g := q.comp (SmoothJets.translation t).toAlgHom
  let k := Ideal.Quotient.mkₐ F (RingHom.ker x.toRingHom ^ d)
  have hg : Function.Surjective g := hq.comp (SmoothJets.translation t).surjective
  have he (i : I) : g (X i) = q (X i) - algebraMap F S (t i) := by
    simp [g,SmoothJets.translation,t]
  have h := span_wordScalars (k.comp g) (Ideal.Quotient.mk_surjective.comp hg)
  have hw : (fun w : List I =>
        k (wordScalar (fun i => q (X i) - algebraMap F S (t i)) w)) =
      wordScalar (fun i => k (g (X i))) := by
    funext w
    induction w with
    | nil => exact map_one k
    | cons i w ih =>
        change k ((q (X i) - algebraMap F S (t i)) *
          wordScalar (fun i => q (X i) - algebraMap F S (t i)) w) =
          k (g (X i)) * wordScalar (fun i => k (g (X i))) w
        rw [map_mul,ih,he]
  change Submodule.span F (Set.range (fun w : List I =>
    k (wordScalar (fun i => q (X i) - algebraMap F S (t i)) w))) = ⊤
  rw [hw]
  exact h

section Action

variable {C V J B A A' : Type} [Fintype V] [CommRing A] [CommRing A']

/-- One column for each selected module generator and each word in a
basis of the jet algebra. -/
def retainedColumns (D : Split I C V A) (w : B → List I) (v : J → V → A) :
    J × B → V → A :=
  fun p => wordProduct D.centered (w p.2) *ᵥ v p.1

theorem retainedColumns_map (f : A →+* A') (D : Split I C V A)
    (w : B → List I) (v : J → V → A) :
    BasicOpenColumns.mapFamily f (retainedColumns D w v) =
      retainedColumns (D.map f) w (BasicOpenColumns.mapFamily f v) := by
  funext p j
  change f ((wordProduct D.centered (w p.2) *ᵥ v p.1) j) = _
  rw [RingHom.map_mulVec, wordProduct_map]
  rfl

variable [Module S (V → F)] [IsScalarTower F S (V → F)]

omit [Algebra F S] [IsScalarTower F S (V → F)] in
/-- Under the centered ambient action each recorded matrix word is
multiplication by the same word in the shifted ring generators. -/
theorem wordProduct_action (D : Split I C V F) (a : I → S)
    (ha : ∀ i z, D.centered i *ᵥ z = a i • z) (w : List I) (z : V → F) :
    wordProduct D.centered w *ᵥ z = wordScalar a w • z := by
  induction w with
  | nil => simp [wordProduct, wordScalar]
  | cons i w ih =>
      change (D.centered i * wordProduct D.centered w) *ᵥ z = _
      rw [← Matrix.mulVec_mulVec,ih,ha]
      exact (mul_smul _ _ _).symm

end Action

end HilbertQuarter.PrimaryCertificate
