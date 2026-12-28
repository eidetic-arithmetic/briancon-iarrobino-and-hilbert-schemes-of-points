import SmoothJetQuotients
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Transport of marked kernels by an algebra isomorphism and a frame -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.SmoothJets
open Matrix

universe u
variable {A R S T : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
    [Algebra A R] [Algebra A S] [Algebra A T] {e : ℕ}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The frame matrix has columns in the transported old frame. Thus the
map to new coordinates multiplies by the inverse frame matrix. -/
def markedTransitionVector (f : R ≃ₐ[A] S) (g : (Matrix (Fin e) (Fin e) S)ˣ) :
    letI := RingHomInvPair.of_ringEquiv f.toRingEquiv
    letI := RingHomInvPair.of_ringEquiv_symm f.toRingEquiv
    (Fin e → R) ≃ₛₗ[(f.toRingEquiv : R →+* S)] (Fin e → S) := by
  letI := RingHomInvPair.of_ringEquiv f.toRingEquiv
  letI := RingHomInvPair.of_ringEquiv_symm f.toRingEquiv
  refine {
    toFun := fun v => (g⁻¹).val *ᵥ (f ∘ v)
    invFun := fun w => f.symm ∘ (g.val *ᵥ w)
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · intro v w
    have h : f ∘ (v+w) = (f ∘ v) + (f ∘ w) := funext fun i => map_add f (v i) (w i)
    change (g⁻¹).val *ᵥ (f ∘ (v+w)) = _
    rw [h, Matrix.mulVec_add]
  · intro r v
    have h : f ∘ (r • v) = f r • (f ∘ v) := funext fun i => map_mul f r (v i)
    change (g⁻¹).val *ᵥ (f ∘ (r • v)) = f r • ((g⁻¹).val *ᵥ (f ∘ v))
    rw [h, Matrix.mulVec_smul]
  · intro v
    funext i
    change f.symm ((g.val *ᵥ ((g⁻¹).val *ᵥ (f ∘ v))) i) = v i
    rw [Matrix.mulVec_mulVec, (show g.val * (g⁻¹).val = 1 from g.val_inv), Matrix.one_mulVec]
    exact f.symm_apply_apply _
  · intro w
    have h : f ∘ (f.symm ∘ (g.val *ᵥ w)) = g.val *ᵥ w := funext fun i => f.apply_symm_apply _
    change (g⁻¹).val *ᵥ (f ∘ (f.symm ∘ (g.val *ᵥ w))) = w
    rw [h, Matrix.mulVec_mulVec, (show (g⁻¹).val * g.val = 1 from g.inv_val), Matrix.one_mulVec]

@[simp] theorem markedTransitionVector_apply (f : R ≃ₐ[A] S) (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (v : Fin e → R) : markedTransitionVector f g v = (g⁻¹).val *ᵥ (f ∘ v) := rfl

/-- The induced equivalence of the actual stable kernels. -/
abbrev markedTransitionKernel (f : R ≃ₐ[A] S) (g : (Matrix (Fin e) (Fin e) S)ˣ) :
    Submodule R (Fin e → R) ≃o Submodule S (Fin e → S) :=
  Submodule.orderIsoMapComap (markedTransitionVector f g)

/-- The same quotient, expressed in the new ambient algebra and frame,
is canonically identified over the test algebra. -/
def markedTransitionQuotient (f : R ≃ₐ[A] S) (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule R (Fin e → R)) :
    ((Fin e → R) ⧸ W) ≃ₗ[A] ((Fin e → S) ⧸ markedTransitionKernel f g W) :=
  quotientBaseLinearEquiv (K := A) (M := Fin e → R) (N := Fin e → S) f (markedTransitionVector f g) W

@[simp] theorem markedTransitionQuotient_mk (f : R ≃ₐ[A] S) (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule R (Fin e → R)) (v : Fin e → R) :
    markedTransitionQuotient f g W (W.mkQ v) =
      (markedTransitionKernel f g W).mkQ (markedTransitionVector f g v) := rfl

/-- The coordinate formula is compatible with arbitrary maps of test
algebras. The ambient maps need not be surjective or flat. -/
theorem markedTransitionVector_natural {B R' S' : Type u} [CommRing B] [CommRing R'] [CommRing S']
    [Algebra B R'] [Algebra B S'] (f : R ≃ₐ[A] S) (f' : R' ≃ₐ[B] S')
    (g : (Matrix (Fin e) (Fin e) S)ˣ) (g' : (Matrix (Fin e) (Fin e) S')ˣ)
    (r : R →+* R') (s : S →+* S')
    (hf : ∀ x, s (f x) = f' (r x))
    (hg : Units.map s.mapMatrix.toMonoidHom g = g') (v : Fin e → R) :
    s ∘ markedTransitionVector f g v = markedTransitionVector f' g' (r ∘ v) := by
  have hm : (g⁻¹).val.map s = (g'⁻¹).val := by
    change (Units.map s.mapMatrix.toMonoidHom g⁻¹).val = (g'⁻¹).val
    rw [map_inv, hg]
  funext i
  change s (((g⁻¹).val *ᵥ (f ∘ v)) i) = ((g'⁻¹).val *ᵥ (f' ∘ (r ∘ v))) i
  rw [s.map_mulVec, hm]
  have he : s ∘ (f ∘ v) = f' ∘ (r ∘ v) := funext fun j => hf (v j)
  rw [he]

/-- Extending the coefficients of the actual kernel commutes with the
combined algebra and frame transition. -/
theorem markedTransitionKernel_natural {B R' S' : Type u} [CommRing B] [CommRing R'] [CommRing S']
    [Algebra B R'] [Algebra B S'] (f : R ≃ₐ[A] S) (f' : R' ≃ₐ[B] S')
    (g : (Matrix (Fin e) (Fin e) S)ˣ) (g' : (Matrix (Fin e) (Fin e) S')ˣ)
    (r : R →+* R') (s : S →+* S') (hf : ∀ x, s (f x) = f' (r x))
    (hg : Units.map s.mapMatrix.toMonoidHom g = g') (W : Submodule R (Fin e → R)) :
    markedTransitionKernel f' g' (Submodule.span R' ((fun v => r ∘ v) '' (W : Set _))) =
      Submodule.span S' ((fun v => s ∘ v) '' (markedTransitionKernel f g W : Set _)) := by
  change (Submodule.span R' _).map (markedTransitionVector f' g').toLinearMap = _
  rw [Submodule.map_span]
  apply congrArg (Submodule.span S')
  change markedTransitionVector f' g' '' ((fun v => r ∘ v) '' (W : Set _)) =
    (fun v => s ∘ v) '' (markedTransitionVector f g '' (W : Set _))
  simp only [Set.image_image]
  exact congrArg (fun F : (Fin e → R) → (Fin e → S') => F '' (W : Set _))
    (funext fun v => (markedTransitionVector_natural f f' g g' r s hf hg v).symm)

/-- Both coordinate transitions compose by multiplying the transported
first frame and the second frame in that order. -/
theorem markedTransitionVector_trans (f : R ≃ₐ[A] S) (h : S ≃ₐ[A] T)
    (g : (Matrix (Fin e) (Fin e) S)ˣ) (k : (Matrix (Fin e) (Fin e) T)ˣ) (v : Fin e → R) :
    markedTransitionVector h k (markedTransitionVector f g v) =
      markedTransitionVector (f.trans h) (Units.map h.toRingHom.mapMatrix.toMonoidHom g * k) v := by
  have he : h ∘ ((g⁻¹).val *ᵥ (f ∘ v)) = (g⁻¹).val.map h.toRingHom *ᵥ (h ∘ (f ∘ v)) :=
    funext fun j => h.toRingHom.map_mulVec _ _ j
  simp only [markedTransitionVector_apply]
  rw [he, Matrix.mulVec_mulVec, _root_.mul_inv_rev, Units.val_mul, ← map_inv]
  rfl

/-- The coordinate cocycle is an equality of actual kernels. -/
theorem markedTransitionKernel_trans (f : R ≃ₐ[A] S) (h : S ≃ₐ[A] T)
    (g : (Matrix (Fin e) (Fin e) S)ˣ) (k : (Matrix (Fin e) (Fin e) T)ˣ)
    (W : Submodule R (Fin e → R)) :
    markedTransitionKernel h k (markedTransitionKernel f g W) =
      markedTransitionKernel (f.trans h) (Units.map h.toRingHom.mapMatrix.toMonoidHom g * k) W := by
  ext v
  change v ∈ (W.map (markedTransitionVector f g).toLinearMap).map (markedTransitionVector h k).toLinearMap ↔
    v ∈ W.map (markedTransitionVector (f.trans h) (Units.map h.toRingHom.mapMatrix.toMonoidHom g * k)).toLinearMap
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(markedTransitionVector_trans f h g k u).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨markedTransitionVector f g u,⟨u,hu,rfl⟩,markedTransitionVector_trans f h g k u⟩

end HilbertQuarter.SmoothJets
