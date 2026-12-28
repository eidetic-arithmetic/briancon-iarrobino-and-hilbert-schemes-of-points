import AffineMarkedKernelTransition
import PresentedLocalizationTensor
import PresentedQuotPrincipalRepresented

/-! # Comparison of supported Quot charts across a framed principal overlap -/

noncomputable section
open scoped Classical TensorProduct
namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotPrincipal SmoothJets

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {m m' e n : ℕ} {J : Ideal (Pol K m)} {g : Pol K m} {I : Ideal (Pol K m')} {t : Pol K m'}

private abbrev principalTensorTransition (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t) :
    A ⊗[K] PrincipalAmbient J g ≃ₐ[A] A ⊗[K] PrincipalAmbient I t :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) F

/-- Change the presentation of the common principal open over a test algebra. -/
def principalAmbientTransition (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t) :
    LocalizedTest J g A ≃ₐ[A] LocalizedTest I t A :=
  (principalAmbientTensor J g).symm.trans
    ((principalTensorTransition F).trans (principalAmbientTensor I t))

private theorem principalTensorTransition_natural
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t) (f : A →ₐ[K] B)
    (w : A ⊗[K] PrincipalAmbient J g) :
    coefficientMap f (principalTensorTransition F w) = principalTensorTransition F (coefficientMap f w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp [coefficientMap]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Changing the presentation commutes with all test-algebra maps. -/
theorem principalAmbientTransition_natural
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t) (f : A →ₐ[K] B)
    (x : LocalizedTest J g A) :
    localizedTestCoefficient I t f (principalAmbientTransition F x) =
      principalAmbientTransition F (localizedTestCoefficient J g f x) := by
  obtain ⟨w,rfl⟩ := (principalAmbientTensor (A := A) J g).surjective x
  simp only [principalAmbientTransition, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    principalAmbientTensor_natural, principalTensorTransition_natural]

private def principalFrameEntry (I : Ideal (Pol K m')) (t : Pol K m') :
    PrincipalAmbient I t →+* LocalizedTest I t A :=
  (principalAmbientTensor I t).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := PrincipalAmbient I t)).toRingHom

/-- Extend an invertible change of frame on the common open to a test algebra. -/
def principalFrameTransition (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ) :
    (Matrix (Fin e) (Fin e) (LocalizedTest I t A))ˣ :=
  Units.map (principalFrameEntry (A := A) I t).mapMatrix.toMonoidHom G

theorem principalFrameTransition_natural
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ) (f : A →ₐ[K] B) :
    Units.map (localizedTestCoefficient I t f).toRingHom.mapMatrix.toMonoidHom
      (principalFrameTransition (A := A) G) = principalFrameTransition (A := B) G := by
  apply Units.ext
  ext i j
  change localizedTestCoefficient I t f (principalAmbientTensor I t ((1 : A) ⊗ₜ[K] G.val i j)) =
    principalAmbientTensor I t ((1 : B) ⊗ₜ[K] G.val i j)
  rw [principalAmbientTensor_natural]
  simp [coefficientMap]

/-- The equivalence of the actual marked stable kernels in a common principal open. -/
abbrev principalTransitionKernel
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ) :
    Submodule (LocalizedTest J g A) (Fin e → LocalizedTest J g A) ≃o
      Submodule (LocalizedTest I t A) (Fin e → LocalizedTest I t A) :=
  markedTransitionKernel (principalAmbientTransition F) (principalFrameTransition G)

set_option maxRecDepth 1500 in
set_option maxHeartbeats 750000 in
/-- The transported actual kernel commutes with taking the span of the
extended relations over an arbitrary test algebra. -/
theorem principalTransitionKernel_natural
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ) (f : A →ₐ[K] B)
    (W : Submodule (LocalizedTest J g A) (Fin e → LocalizedTest J g A)) :
    principalTransitionKernel F G (Submodule.span _ (localizedCoefficientVector J g f '' (W : Set _))) =
      Submodule.span _ (localizedCoefficientVector I t f '' (principalTransitionKernel F G W : Set _)) :=
  markedTransitionKernel_natural (principalAmbientTransition F) (principalAmbientTransition F)
    (principalFrameTransition G) (principalFrameTransition G) (localizedTestCoefficient J g f).toRingHom
    (localizedTestCoefficient I t f).toRingHom (principalAmbientTransition_natural F f)
    (principalFrameTransition_natural G f) W

variable (i : Index m e n) (j : Index m' e n)
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)

/-- Points in the first support chart whose transported quotient has the
chosen word basis of the second chart. -/
abbrev PrincipalTransitionSource (A : Type) [CommRing A] [Algebra K A] :=
  {p : Localization.Away (principalSupportDet i J g) →ₐ[K] A //
    Function.Bijective (localizedBasisMap j I t
      (principalTransitionKernel F G (principalSupportKernels i J g p).val))}

/-- Points in the second support chart whose quotient in the original
coordinates has the chosen word basis of the first chart. -/
abbrev PrincipalTransitionTarget (A : Type) [CommRing A] [Algebra K A] :=
  {q : Localization.Away (principalSupportDet j I t) →ₐ[K] A //
    Function.Bijective (localizedBasisMap i J g
      ((principalTransitionKernel F G).symm (principalSupportKernels j I t q).val))}

/-- Comparison of the two normalized cut charts over every test algebra. -/
def principalTransitionPoints :
    PrincipalTransitionSource i j F G A ≃ PrincipalTransitionTarget i j F G A where
  toFun p := by
    let W := principalSupportKernels i J g p.val
    let V := principalTransitionKernel F G W.val
    let q := (principalSupportKernels j I t).symm ⟨V,p.property⟩
    refine ⟨q,?_⟩
    have h : (principalSupportKernels j I t q).val = V :=
      congrArg Subtype.val ((principalSupportKernels j I t).apply_symm_apply ⟨V,p.property⟩)
    rw [h, show (principalTransitionKernel F G).symm V = W.val from
      (principalTransitionKernel F G).symm_apply_apply W.val]
    exact W.property
  invFun q := by
    let V := principalSupportKernels j I t q.val
    let W := (principalTransitionKernel F G).symm V.val
    let p := (principalSupportKernels i J g).symm ⟨W,q.property⟩
    refine ⟨p,?_⟩
    have h : (principalSupportKernels i J g p).val = W :=
      congrArg Subtype.val ((principalSupportKernels i J g).apply_symm_apply ⟨W,q.property⟩)
    rw [h,show principalTransitionKernel F G W = V.val from
      (principalTransitionKernel F G).apply_symm_apply V.val]
    exact V.property
  left_inv p := by
    apply Subtype.ext
    apply (principalSupportKernels i J g).injective
    apply Subtype.ext
    simpa only [Equiv.apply_symm_apply] using
      (principalTransitionKernel F G).symm_apply_apply (principalSupportKernels i J g p.val).val
  right_inv q := by
    apply Subtype.ext
    apply (principalSupportKernels j I t).injective
    apply Subtype.ext
    simpa only [Equiv.apply_symm_apply] using
      (principalTransitionKernel F G).apply_symm_apply (principalSupportKernels j I t q.val).val

/-- The comparison identifies the actual stable kernels by the specified
algebra isomorphism and frame, including the marked generators. -/
@[simp] theorem principalTransitionPoints_kernel (p : PrincipalTransitionSource i j F G A) :
    (principalSupportKernels j I t (principalTransitionPoints i j F G p).val).val =
      principalTransitionKernel F G (principalSupportKernels i J g p.val).val :=
  congrArg Subtype.val ((principalSupportKernels j I t).apply_symm_apply _)

private theorem principalTransition_specialized_kernel
    (p : PrincipalTransitionSource i j F G A) (f : A →ₐ[K] B) :
    (principalSupportKernels j I t (f.comp (principalTransitionPoints i j F G p).val)).val =
      principalTransitionKernel F G (principalSupportKernels i J g (f.comp p.val)).val := by
  rw [principalSupportKernels_natural, principalSupportKernels_natural,
    principalTransitionPoints_kernel, principalTransitionKernel_natural]

/-- The cut condition is preserved by arbitrary change of coefficients. -/
def principalTransitionSource_baseChange
    (p : PrincipalTransitionSource i j F G A) (f : A →ₐ[K] B) :
    PrincipalTransitionSource i j F G B :=
  ⟨f.comp p.val, principalTransition_specialized_kernel i j F G p f ▸
    (principalSupportKernels j I t (f.comp (principalTransitionPoints i j F G p).val)).property⟩

/-- Comparing normalized charts commutes with every test-algebra map. -/
theorem principalTransitionPoints_natural
    (p : PrincipalTransitionSource i j F G A) (f : A →ₐ[K] B) :
    (principalTransitionPoints i j F G (principalTransitionSource_baseChange i j F G p f)).val =
      f.comp (principalTransitionPoints i j F G p).val := by
  apply (principalSupportKernels j I t).injective
  apply Subtype.ext
  rw [principalTransitionPoints_kernel, principalTransition_specialized_kernel]
  rfl

end HilbertQuarter.QuotScheme
