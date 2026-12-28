import SmoothJetQuotients
import SmoothJetCoordinates
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Determinant

/-! # Changing the frame of a marked affine quotient -/

noncomputable section
open scoped Classical TensorProduct BigOperators

namespace HilbertQuarter.SmoothJets

universe u
open Matrix

variable {K S A : Type u} [CommRing K] [CommRing S] [CommRing A]
  [Algebra K S] [Algebra K A] {e n : ℕ}

/-- The finite free ambient module on the base-changed affine algebra. -/
abbrev AffineFree (K S A : Type u) [CommRing K] [CommRing S] [CommRing A]
    [Algebra K S] [Algebra K A] (e : ℕ) := Fin e → A ⊗[K] S

/-- The columns of the frame matrix express the new generators in the old
frame. The entries are transported along `s ↦ 1 ⊗ s`. -/
def tensorFrame (g : (Matrix (Fin e) (Fin e) S)ˣ) :
    (Matrix (Fin e) (Fin e) (A ⊗[K] S))ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight (R := K) (A := A) (B := S)).toRingHom.mapMatrix).toMonoidHom g

/-- Convert coordinates in the new frame into coordinates in the old frame. -/
def frameVector (g : (Matrix (Fin e) (Fin e) S)ˣ) :
    AffineFree K S A e ≃ₗ[A ⊗[K] S] AffineFree K S A e :=
  (Matrix.GeneralLinearGroup.toLin (tensorFrame (K := K) (A := A) g)).toLinearEquiv

@[simp] theorem frameVector_apply (g : (Matrix (Fin e) (Fin e) S)ˣ) (v : AffineFree K S A e) :
    frameVector g v = (tensorFrame (K := K) (A := A) g : Matrix _ _ _) *ᵥ v := rfl

@[simp] theorem tensorFrame_entry (g : (Matrix (Fin e) (Fin e) S)ˣ) (i j : Fin e) :
    (tensorFrame (K := K) (A := A) g : Matrix _ _ _) i j = (1 : A) ⊗ₜ[K] (g.val i j) := rfl

/-- The transition follows matrix multiplication in the order of composing
new-to-old coordinate maps. -/
theorem frameVector_mul (g h : (Matrix (Fin e) (Fin e) S)ˣ) (v : AffineFree K S A e) :
    frameVector (g*h) v = frameVector g (frameVector h v) := by
  rw [frameVector_apply, frameVector_apply, frameVector_apply, Matrix.mulVec_mulVec]
  have he : tensorFrame (K := K) (A := A) (g*h) = tensorFrame g * tensorFrame h := map_mul _ _ _
  rw [he, Units.val_mul]

@[simp] theorem frameVector_one (v : AffineFree K S A e) :
    frameVector (1 : (Matrix (Fin e) (Fin e) S)ˣ) v = v := by
  rw [frameVector_apply]
  have h : tensorFrame (K := K) (A := A) (1 : (Matrix (Fin e) (Fin e) S)ˣ) = 1 := map_one _
  rw [h, Units.val_one, Matrix.one_mulVec]

/-- Pull back the old kernel along the new marked frame. -/
def reframeKernel (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) : Submodule (A ⊗[K] S) (AffineFree K S A e) :=
  W.comap (frameVector g).toLinearMap

@[simp] theorem mem_reframeKernel (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (v : AffineFree K S A e) :
    v ∈ reframeKernel g W ↔ frameVector g v ∈ W := Iff.rfl

@[simp] theorem reframeKernel_one (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    reframeKernel (1 : (Matrix (Fin e) (Fin e) S)ˣ) W = W := by
  ext v
  simp only [mem_reframeKernel, frameVector_one]

/-- The kernel transitions satisfy the frame cocycle. -/
theorem reframeKernel_mul (g h : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    reframeKernel (g*h) W = reframeKernel h (reframeKernel g W) := by
  ext v
  simp only [mem_reframeKernel, frameVector_mul]

/-- The change of marks preserves the actual quotient as an affine module. -/
def reframeQuotient (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    (AffineFree K S A e ⧸ reframeKernel g W) ≃ₗ[A ⊗[K] S] (AffineFree K S A e ⧸ W) :=
  Submodule.Quotient.equiv _ _ (frameVector g)
    (by
      change (W.comap (frameVector g).toLinearMap).map (frameVector g).toLinearMap = W
      exact Submodule.map_comap_eq_of_surjective (frameVector g).surjective W)

@[simp] theorem reframeQuotient_mk (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (v : AffineFree K S A e) :
    reframeQuotient g W ((reframeKernel g W).mkQ v) = W.mkQ (frameVector g v) := rfl

/-- On representatives, the two quotient equivalences compose to the
equivalence for the product transition matrix. -/
theorem reframeQuotient_cocycle_mk (g h : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (v : AffineFree K S A e) :
    reframeQuotient g W (reframeQuotient h (reframeKernel g W)
      ((reframeKernel h (reframeKernel g W)).mkQ v)) =
      reframeQuotient (g*h) W ((reframeKernel (g*h) W).mkQ v) := by
  simp only [reframeQuotient_mk, frameVector_mul]

/-- The quotient targets have equal rank over the test algebra. -/
theorem reframeQuotient_finrank (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    Module.finrank A (AffineFree K S A e ⧸ reframeKernel g W) =
      Module.finrank A (AffineFree K S A e ⧸ W) :=
  ((reframeQuotient g W).restrictScalars A).finrank_eq

/-- The new mark is the indicated combination of the old marks, with the
coefficients acting in the quotient module. -/
theorem reframeQuotient_mark (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (j : Fin e) :
    reframeQuotient g W ((reframeKernel g W).mkQ (Pi.single j 1)) =
      ∑ i, ((1 : A) ⊗ₜ[K] g.val i j) • W.mkQ (Pi.single i 1) := by
  rw [reframeQuotient_mk, frameVector_apply, Matrix.mulVec_single_one]
  have h : (∑ i, ((1 : A) ⊗ₜ[K] g.val i j) • W.mkQ (Pi.single i 1)) =
      W.mkQ (∑ i, ((1 : A) ⊗ₜ[K] g.val i j) • (Pi.single i 1 : AffineFree K S A e)) := by
    simp only [map_sum, map_smul]
  rw [h]
  apply congrArg W.mkQ
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Finite free quotient rank over the test algebra is independent of the
frame. -/
def reframeFreeQuotients (g : (Matrix (Fin e) (Fin e) S)ˣ) :
    FreeQuotientKernels A (A ⊗[K] S) (AffineFree K S A e) n ≃
      FreeQuotientKernels A (A ⊗[K] S) (AffineFree K S A e) n where
  toFun W := ⟨reframeKernel g W.val, ⟨W.property.some.map ((reframeQuotient g W.val).symm.restrictScalars A)⟩⟩
  invFun W := ⟨reframeKernel g⁻¹ W.val, ⟨W.property.some.map ((reframeQuotient g⁻¹ W.val).symm.restrictScalars A)⟩⟩
  left_inv W := Subtype.ext (by change reframeKernel g⁻¹ (reframeKernel g W.val) = W.val; rw [← reframeKernel_mul, mul_inv_cancel, reframeKernel_one])
  right_inv W := Subtype.ext (by change reframeKernel g (reframeKernel g⁻¹ W.val) = W.val; rw [← reframeKernel_mul, inv_mul_cancel, reframeKernel_one])

/-- Multiplication by a base-changed affine function on a marked quotient. -/
abbrev frameQuotientAction (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    A ⊗[K] S →ₐ[A] Module.End A (AffineFree K S A e ⧸ W) :=
  Algebra.lsmul (A := A ⊗[K] S) A A (AffineFree K S A e ⧸ W)

/-- Multiplication by an affine function is conjugated by the quotient
equivalence. Only the marked generators change. -/
theorem reframeQuotient_action (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (t : A ⊗[K] S) :
    ((reframeQuotient g W).restrictScalars A).conj (frameQuotientAction (reframeKernel g W) t) =
      frameQuotientAction W t := by
  apply LinearMap.ext
  intro v
  change reframeQuotient g W (t • (reframeQuotient g W).symm v) = t • v
  rw [map_smul, LinearEquiv.apply_symm_apply]

/-- The support-open determinant, and in particular whether it is a unit,
is unchanged by changing frame over any test algebra. -/
theorem reframeQuotient_det (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (t : A ⊗[K] S) :
    (frameQuotientAction (reframeKernel g W) t).det = (frameQuotientAction W t).det := by
  rw [← reframeQuotient_action g W t]
  exact (LinearMap.det_conj _ ((reframeQuotient g W).restrictScalars A)).symm

/-- The principal support-open test is frame independent. -/
theorem reframeQuotient_det_isUnit_iff (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (s : S) :
    IsUnit (frameQuotientAction (reframeKernel g W) ((1 : A) ⊗ₜ[K] s)).det ↔
      IsUnit (frameQuotientAction W ((1 : A) ⊗ₜ[K] s)).det := by
  rw [reframeQuotient_det]

/-- The two frames define the same scheme-theoretic support ideal. -/
theorem reframeQuotient_annihilator (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    Module.annihilator (A ⊗[K] S) (AffineFree K S A e ⧸ reframeKernel g W) =
      Module.annihilator (A ⊗[K] S) (AffineFree K S A e ⧸ W) := by
  ext t
  simp only [Module.mem_annihilator]
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := (reframeQuotient g W).surjective v
    rw [← map_smul,h u,map_zero]
  · intro h v
    apply (reframeQuotient g W).injective
    rw [map_smul,h,map_zero]

end HilbertQuarter.SmoothJets
