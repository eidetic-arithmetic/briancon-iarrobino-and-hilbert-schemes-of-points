import SmoothBundleFrameChange

/-! # Naturality of affine frame changes -/

noncomputable section
open scoped Classical TensorProduct

namespace HilbertQuarter.SmoothJets

universe u
open Matrix

variable {K S T A B : Type u} [CommRing K] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
  [Algebra K S] [Algebra K T] [Algebra K A] [Algebra K B] {e n : ℕ}

section Coefficients

/-- Extend coefficients coordinatewise over any test-algebra map. -/
def frameCoefficientVector (f : A →ₐ[K] B) :
    AffineFree K S A e →ₛₗ[(coefficientMap (S := S) f).toRingHom] AffineFree K S B e where
  toFun v i := coefficientMap f (v i)
  map_add' v w := funext fun i => map_add (coefficientMap f) (v i) (w i)
  map_smul' a v := funext fun i => map_mul (coefficientMap f) a (v i)

/-- The extended kernel is generated over the new affine algebra by the
images of the old kernel. The test-algebra map may be nonflat. -/
def extendFrameKernel (f : A →ₐ[K] B) (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    Submodule (B ⊗[K] S) (AffineFree K S B e) :=
  Submodule.span _ (frameCoefficientVector f '' (W : Set _))

/-- Multiplying with the frame matrix commutes with extending the test algebra. -/
theorem frameVector_coefficient (g : (Matrix (Fin e) (Fin e) S)ˣ) (f : A →ₐ[K] B)
    (v : AffineFree K S A e) :
    frameCoefficientVector f (frameVector g v) = frameVector g (frameCoefficientVector f v) := by
  have h : ((tensorFrame (K := K) (A := A) g : Matrix (Fin e) (Fin e) (A ⊗[K] S)).map
      (coefficientMap (S := S) f).toRingHom) =
      (tensorFrame (K := K) (A := B) g : Matrix (Fin e) (Fin e) (B ⊗[K] S)) := by
    ext i j
    change coefficientMap f ((tensorFrame (K := K) (A := A) g).val i j) =
      (tensorFrame (K := K) (A := B) g).val i j
    rw [tensorFrame_entry, tensorFrame_entry]
    simp [coefficientMap]
  rw [frameVector_apply, frameVector_apply]
  funext i
  change (coefficientMap (S := S) f).toRingHom (((tensorFrame (K := K) (A := A) g).val *ᵥ v) i) = _
  rw [RingHom.map_mulVec (coefficientMap f).toRingHom, h]
  rfl

private theorem reframeKernel_image (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    reframeKernel g W = W.map (frameVector g⁻¹).toLinearMap := by
  ext v
  constructor
  · intro hv
    refine ⟨frameVector g v, (mem_reframeKernel g W v).mp hv, ?_⟩
    change frameVector g⁻¹ (frameVector g v) = v
    rw [← frameVector_mul, inv_mul_cancel, frameVector_one]
  · rintro ⟨v,hv,rfl⟩
    rw [mem_reframeKernel]
    change frameVector g (frameVector g⁻¹ v) ∈ W
    rwa [← frameVector_mul, mul_inv_cancel, frameVector_one]

/-- The actual kernel transition commutes with extension of every test
algebra, expressed by the span of the extended relations. -/
theorem reframeKernel_extend (g : (Matrix (Fin e) (Fin e) S)ˣ) (f : A →ₐ[K] B)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    extendFrameKernel f (reframeKernel g W) = reframeKernel g (extendFrameKernel f W) := by
  rw [reframeKernel_image g W, reframeKernel_image g (extendFrameKernel f W)]
  unfold extendFrameKernel
  rw [Submodule.map_span]
  apply congrArg (Submodule.span (B ⊗[K] S))
  change frameCoefficientVector f '' (frameVector (K := K) (A := A) g⁻¹ '' (W : Set _)) =
    frameVector (K := K) (A := B) g⁻¹ '' (frameCoefficientVector f '' (W : Set _))
  simp only [Set.image_image]
  exact congrArg (fun p : AffineFree K S A e → AffineFree K S B e => p '' (W : Set _))
    (funext (frameVector_coefficient g⁻¹ f))

/-- The coefficient-module span version of the extension identity, used
when base change of field-valued kernels is stated after restricting scalars. -/
theorem reframeKernel_coefficient_span (g : (Matrix (Fin e) (Fin e) S)ˣ) (f : A →ₐ[K] B)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e))
    (W' : Submodule (B ⊗[K] S) (AffineFree K S B e))
    (hW : W'.restrictScalars B = Submodule.span B (frameCoefficientVector f '' (W : Set _))) :
    (reframeKernel g W').restrictScalars B =
      Submodule.span B (frameCoefficientVector f '' (reframeKernel g W : Set _)) := by
  let E := ((frameVector (K := K) (A := B) g⁻¹).restrictScalars B).toLinearMap
  have h : (reframeKernel g W').restrictScalars B = (W'.restrictScalars B).map E := by
    rw [reframeKernel_image]
    rfl
  rw [h, hW, Submodule.map_span, reframeKernel_image g W]
  apply congrArg (Submodule.span B)
  change frameVector (K := K) (A := B) g⁻¹ '' (frameCoefficientVector f '' (W : Set _)) =
    frameCoefficientVector f '' (frameVector (K := K) (A := A) g⁻¹ '' (W : Set _))
  simp only [Set.image_image]
  exact congrArg (fun p : AffineFree K S A e → AffineFree K S B e => p '' (W : Set _))
    (funext (frameVector_coefficient g⁻¹ f)).symm

/-- The map on actual quotients induced by extending test coefficients. -/
def extendFrameQuotient (f : A →ₐ[K] B) (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    (AffineFree K S A e ⧸ W) →ₛₗ[(coefficientMap (S := S) f).toRingHom]
      (AffineFree K S B e ⧸ extendFrameKernel f W) :=
  W.mapQ _ (frameCoefficientVector f) (fun v hv => Submodule.subset_span ⟨v,hv,rfl⟩)

/-- Extend the coefficients in the new frame, using the transitioned
kernel of the extended quotient as the destination. -/
def extendReframedQuotient (g : (Matrix (Fin e) (Fin e) S)ˣ) (f : A →ₐ[K] B)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    (AffineFree K S A e ⧸ reframeKernel g W) →ₛₗ[(coefficientMap (S := S) f).toRingHom]
      (AffineFree K S B e ⧸ reframeKernel g (extendFrameKernel f W)) :=
  (reframeKernel g W).mapQ _ (frameCoefficientVector f) (by
    intro v hv
    change frameCoefficientVector f v ∈ reframeKernel g (extendFrameKernel f W)
    rw [← reframeKernel_extend]
    exact Submodule.subset_span ⟨v,hv,rfl⟩)

/-- The frame equivalence of the actual targets commutes with extending
test coefficients. -/
theorem reframeQuotient_extend (g : (Matrix (Fin e) (Fin e) S)ˣ) (f : A →ₐ[K] B)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e))
    (v : AffineFree K S A e ⧸ reframeKernel g W) :
    reframeQuotient g (extendFrameKernel f W) (extendReframedQuotient g f W v) =
      extendFrameQuotient f W (reframeQuotient g W v) := by
  obtain ⟨x,rfl⟩ := (reframeKernel g W).mkQ_surjective v
  change reframeQuotient g (extendFrameKernel f W)
      ((reframeKernel g (extendFrameKernel f W)).mkQ (frameCoefficientVector f x)) = _
  rw [reframeQuotient_mk, reframeQuotient_mk]
  change (extendFrameKernel f W).mkQ (frameVector g (frameCoefficientVector f x)) =
    (extendFrameKernel f W).mkQ (frameCoefficientVector f (frameVector g x))
  rw [frameVector_coefficient]

end Coefficients

section AffineAlgebra

/-- Change the entries of a transition matrix along an affine algebra map. -/
def mapFrame (f : S →ₐ[K] T) (g : (Matrix (Fin e) (Fin e) S)ˣ) : (Matrix (Fin e) (Fin e) T)ˣ :=
  Units.map f.toRingHom.mapMatrix.toMonoidHom g

private abbrev frameTensorMap (f : S →ₐ[K] T) : A ⊗[K] S →ₐ[A] A ⊗[K] T :=
  Algebra.TensorProduct.map (AlgHom.id A A) f

/-- Apply an affine algebra map to the coordinates of a free vector. -/
def frameAlgebraVector (f : S →ₐ[K] T) :
    AffineFree K S A e →ₛₗ[(frameTensorMap (A := A) f).toRingHom] AffineFree K T A e where
  toFun v i := frameTensorMap f (v i)
  map_add' v w := funext fun i => map_add (frameTensorMap f) (v i) (w i)
  map_smul' a v := funext fun i => map_mul (frameTensorMap f) a (v i)

/-- In particular, changing frame is compatible with localizing the
affine algebra. The same formula holds for arbitrary affine algebra maps. -/
theorem frameVector_algebraMap (g : (Matrix (Fin e) (Fin e) S)ˣ) (f : S →ₐ[K] T)
    (v : AffineFree K S A e) :
    frameAlgebraVector f (frameVector g v) = frameVector (mapFrame f g) (frameAlgebraVector f v) := by
  have h : ((tensorFrame (K := K) (A := A) g : Matrix (Fin e) (Fin e) (A ⊗[K] S)).map
      (frameTensorMap (A := A) f).toRingHom) =
      (tensorFrame (K := K) (A := A) (mapFrame f g) : Matrix (Fin e) (Fin e) (A ⊗[K] T)) := by
    ext i j
    change frameTensorMap f ((tensorFrame (K := K) (A := A) g).val i j) =
      (tensorFrame (K := K) (A := A) (mapFrame f g)).val i j
    rw [tensorFrame_entry, tensorFrame_entry]
    change frameTensorMap f ((1 : A) ⊗ₜ[K] g.val i j) = (1 : A) ⊗ₜ[K] f (g.val i j)
    simp
  rw [frameVector_apply, frameVector_apply]
  funext i
  change (frameTensorMap (A := A) f).toRingHom (((tensorFrame (K := K) (A := A) g).val *ᵥ v) i) = _
  rw [RingHom.map_mulVec (frameTensorMap (A := A) f).toRingHom, h]
  rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

abbrev frameTensorEquiv (f : S ≃ₐ[K] T) : A ⊗[K] S ≃ₐ[A] A ⊗[K] T :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) f

/-- The free modules on two isomorphic affine algebras are semilinearly
isomorphic over every test algebra. -/
def frameAlgebraVectorEquiv (f : S ≃ₐ[K] T) :
    letI := RingHomInvPair.of_ringEquiv (frameTensorEquiv (A := A) f).toRingEquiv
    letI := RingHomInvPair.of_ringEquiv_symm (frameTensorEquiv (A := A) f).toRingEquiv
    AffineFree K S A e ≃ₛₗ[(↑(frameTensorEquiv (A := A) f).toRingEquiv : A ⊗[K] S →+* A ⊗[K] T)]
      AffineFree K T A e := by
  letI := RingHomInvPair.of_ringEquiv (frameTensorEquiv (A := A) f).toRingEquiv
  letI := RingHomInvPair.of_ringEquiv_symm (frameTensorEquiv (A := A) f).toRingEquiv
  exact {
    toFun v i := frameTensorEquiv f (v i)
    invFun v i := (frameTensorEquiv f).symm (v i)
    left_inv v := funext fun i => (frameTensorEquiv f).symm_apply_apply (v i)
    right_inv v := funext fun i => (frameTensorEquiv f).apply_symm_apply (v i)
    map_add' v w := funext fun i => map_add (frameTensorEquiv f) (v i) (w i)
    map_smul' a v := funext fun i => map_mul (frameTensorEquiv f) a (v i) }

/-- Transport the actual kernel along the isomorphism of affine algebras. -/
abbrev frameAlgebraKernel (f : S ≃ₐ[K] T) :
    Submodule (A ⊗[K] S) (AffineFree K S A e) ≃o Submodule (A ⊗[K] T) (AffineFree K T A e) :=
  Submodule.orderIsoMapComap (frameAlgebraVectorEquiv f)

/-- Algebra transport and frame changes commute on actual submodule
kernels. This applies to the two coordinate descriptions of an overlap. -/
theorem frameAlgebraKernel_reframe (f : S ≃ₐ[K] T) (g : (Matrix (Fin e) (Fin e) S)ˣ)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    frameAlgebraKernel f (reframeKernel g W) = reframeKernel (mapFrame f.toAlgHom g) (frameAlgebraKernel f W) := by
  ext y
  obtain ⟨x,rfl⟩ := (frameAlgebraVectorEquiv (A := A) f).surjective y
  have h : frameAlgebraVectorEquiv (A := A) f (frameVector g x) =
      frameVector (mapFrame f.toAlgHom g) (frameAlgebraVectorEquiv (A := A) f x) :=
    frameVector_algebraMap g f.toAlgHom x
  rw [mem_reframeKernel, ← h]
  change (frameAlgebraVectorEquiv f x) ∈ (reframeKernel g W).map (frameAlgebraVectorEquiv f).toLinearMap ↔
    (frameAlgebraVectorEquiv f (frameVector g x)) ∈ W.map (frameAlgebraVectorEquiv f).toLinearMap
  have hm (V : Submodule (A ⊗[K] S) (AffineFree K S A e)) (z : AffineFree K S A e) :
      (frameAlgebraVectorEquiv (A := A) f) z ∈ V.map (frameAlgebraVectorEquiv f).toLinearMap ↔ z ∈ V := by
    constructor
    · rintro ⟨w,hw,he⟩
      rwa [((frameAlgebraVectorEquiv (A := A) f).injective he)] at hw
    · intro hz
      exact ⟨z,hz,rfl⟩
  rw [hm,hm,mem_reframeKernel]

/-- Algebra transport preserves the rank of the actual free quotient over
the test algebra. -/
def frameAlgebraFreeQuotients (f : S ≃ₐ[K] T) :
    FreeQuotientKernels A (A ⊗[K] S) (AffineFree K S A e) n ≃
      FreeQuotientKernels A (A ⊗[K] T) (AffineFree K T A e) n :=
  freeQuotientKernelsEquiv (frameTensorEquiv f) (frameAlgebraVectorEquiv f) n

set_option maxHeartbeats 750000 in
/-- Transport of the actual quotient is linear over the test algebra. -/
def frameAlgebraQuotient (f : S ≃ₐ[K] T) (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) :
    (AffineFree K S A e ⧸ W) ≃ₗ[A] (AffineFree K T A e ⧸ frameAlgebraKernel f W) :=
  quotientBaseLinearEquiv (K := A) (M := AffineFree K S A e) (N := AffineFree K T A e)
    (frameTensorEquiv (A := A) f) (frameAlgebraVectorEquiv (A := A) f) W

@[simp] theorem frameAlgebraQuotient_mk (f : S ≃ₐ[K] T)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (v : AffineFree K S A e) :
    frameAlgebraQuotient f W (W.mkQ v) =
      (frameAlgebraKernel f W).mkQ (frameAlgebraVectorEquiv f v) := rfl

/-- The action of an affine function agrees with the action of its
transported function on the transported quotient. -/
theorem frameAlgebraQuotient_action (f : S ≃ₐ[K] T)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (t : A ⊗[K] S) :
    (frameAlgebraQuotient f W).conj (frameQuotientAction W t) =
      frameQuotientAction (frameAlgebraKernel f W) (frameTensorEquiv f t) := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (frameAlgebraQuotient f W).surjective z
  change frameAlgebraQuotient f W (t • (frameAlgebraQuotient f W).symm (frameAlgebraQuotient f W v)) =
    frameTensorEquiv f t • frameAlgebraQuotient f W v
  rw [LinearEquiv.symm_apply_apply]
  obtain ⟨w,rfl⟩ := W.mkQ_surjective v
  rw [← W.mkQ.map_smul, frameAlgebraQuotient_mk, frameAlgebraQuotient_mk]
  rw [(frameAlgebraVectorEquiv (A := A) f).map_smulₛₗ]
  exact (frameAlgebraKernel f W).mkQ.map_smul _ _

/-- The determinant-support criterion is unchanged by identifying the
affine algebras on an overlap. -/
theorem frameAlgebraQuotient_det (f : S ≃ₐ[K] T)
    (W : Submodule (A ⊗[K] S) (AffineFree K S A e)) (t : A ⊗[K] S) :
    (frameQuotientAction (frameAlgebraKernel f W) (frameTensorEquiv f t)).det =
      (frameQuotientAction W t).det := by
  rw [← frameAlgebraQuotient_action f W t]
  change ((frameAlgebraQuotient f W).toLinearMap ∘ₗ frameQuotientAction W t ∘ₗ
    (frameAlgebraQuotient f W).symm.toLinearMap).det = _
  exact LinearMap.det_conj (frameQuotientAction W t) (frameAlgebraQuotient f W)

end AffineAlgebra

end HilbertQuarter.SmoothJets
