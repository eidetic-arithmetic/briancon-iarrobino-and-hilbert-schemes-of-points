import PresentedQuotPrincipalOverlap
import SmoothFrameNaturality

/-! # Cocycle for framed principal overlap transitions -/

noncomputable section
open scoped Classical TensorProduct
namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotPrincipal SmoothJets

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m m' m'' e n : ℕ}
    {J : Ideal (Pol K m)} {g : Pol K m} {I : Ideal (Pol K m')} {t : Pol K m'}
    {H : Ideal (Pol K m'')} {u : Pol K m''}

private theorem principalAmbientTransition_tmul
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t) (a : A) (x : PrincipalAmbient J g) :
    principalAmbientTransition F (principalAmbientTensor J g (a ⊗ₜ[K] x)) =
      principalAmbientTensor I t (a ⊗ₜ[K] F x) := by
  simp [principalAmbientTransition]

set_option maxRecDepth 1500 in
private theorem principalAmbientTransition_trans
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (L : PrincipalAmbient I t ≃ₐ[K] PrincipalAmbient H u) :
    (principalAmbientTransition (A := A) F).trans (principalAmbientTransition L) =
      principalAmbientTransition (F.trans L) := by
  ext x
  obtain ⟨w,rfl⟩ := (principalAmbientTensor (A := A) J g).surjective x
  change principalAmbientTransition L (principalAmbientTransition F (principalAmbientTensor J g w)) =
    principalAmbientTransition (F.trans L) (principalAmbientTensor J g w)
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp only [principalAmbientTransition_tmul, AlgEquiv.trans_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem principalAmbientTransition_refl :
    principalAmbientTransition (A := A) (AlgEquiv.refl : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient J g) =
      AlgEquiv.refl := by
  ext x
  obtain ⟨w,rfl⟩ := (principalAmbientTensor (A := A) J g).surjective x
  change principalAmbientTransition (AlgEquiv.refl : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient J g)
      (principalAmbientTensor J g w) = principalAmbientTensor J g w
  induction w using TensorProduct.inductionOn with
  | tmul a b => rw [principalAmbientTransition_tmul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem principalFrameTransition_apply
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ) (i j : Fin e) :
    (principalFrameTransition (A := A) G).val i j = principalAmbientTensor I t ((1 : A) ⊗ₜ[K] G.val i j) := rfl

private theorem principalFrameTransition_map
    (L : PrincipalAmbient I t ≃ₐ[K] PrincipalAmbient H u)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ) :
    Units.map (principalAmbientTransition (A := A) L).toRingHom.mapMatrix.toMonoidHom
      (principalFrameTransition (A := A) G) =
      principalFrameTransition (mapFrame L.toAlgHom G) := by
  apply Units.ext
  ext i j
  change principalAmbientTransition L ((principalFrameTransition (A := A) G).val i j) =
    (principalFrameTransition (A := A) (mapFrame L.toAlgHom G)).val i j
  rw [principalFrameTransition_apply, principalFrameTransition_apply, principalAmbientTransition_tmul]
  rfl

/-- Two framed transports of the actual Quot kernel compose through
the algebra isomorphism and the product of transition matrices. -/
theorem principalTransitionKernel_trans
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (L : PrincipalAmbient I t ≃ₐ[K] PrincipalAmbient H u)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)
    (D : (Matrix (Fin e) (Fin e) (PrincipalAmbient H u))ˣ)
    (W : Submodule (LocalizedTest J g A) (Fin e → LocalizedTest J g A)) :
    principalTransitionKernel L D (principalTransitionKernel F G W) =
      principalTransitionKernel (F.trans L) (mapFrame L.toAlgHom G * D) W := by
  rw [show principalTransitionKernel L D (principalTransitionKernel F G W) = _ from
    markedTransitionKernel_trans (principalAmbientTransition F) (principalAmbientTransition L)
      (principalFrameTransition G) (principalFrameTransition D) W]
  rw [principalAmbientTransition_trans, principalFrameTransition_map]
  unfold principalTransitionKernel principalFrameTransition
  rw [map_mul]

/-- The inverse frame is read in the first coordinate presentation. -/
abbrev principalInverseFrame
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ) :
    (Matrix (Fin e) (Fin e) (PrincipalAmbient J g))ˣ :=
  mapFrame F.symm.toAlgHom G⁻¹

private theorem principalTransitionKernel_refl
    (W : Submodule (LocalizedTest J g A) (Fin e → LocalizedTest J g A)) :
    principalTransitionKernel (AlgEquiv.refl : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient J g) 1 W = W := by
  unfold principalTransitionKernel
  rw [principalAmbientTransition_refl, principalFrameTransition, map_one]
  ext x
  change (∃ y ∈ W, markedTransitionVector (AlgEquiv.refl : LocalizedTest J g A ≃ₐ[A] _) 1 y = x) ↔ x ∈ W
  have he (y : Fin e → LocalizedTest J g A) :
      markedTransitionVector (AlgEquiv.refl : LocalizedTest J g A ≃ₐ[A] _) 1 y = y := by
    rw [markedTransitionVector_apply, inv_one, Units.val_one, Matrix.one_mulVec]
    rfl
  simp only [he]
  exact ⟨fun ⟨y,hy,h⟩ => h ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩

/-- The reverse principal transition is the inverse on actual kernels. -/
theorem principalTransitionKernel_symm
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)
    (V : Submodule (LocalizedTest I t A) (Fin e → LocalizedTest I t A)) :
    (principalTransitionKernel F G).symm V =
      principalTransitionKernel F.symm (principalInverseFrame F G) V := by
  obtain ⟨W,rfl⟩ := (principalTransitionKernel F G).surjective V
  rw [OrderIso.symm_apply_apply, principalTransitionKernel_trans, AlgEquiv.self_trans_symm]
  change W = principalTransitionKernel (AlgEquiv.refl : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient J g)
    (mapFrame F.symm.toAlgHom G * mapFrame F.symm.toAlgHom G⁻¹) W
  have he : mapFrame F.symm.toAlgHom G * mapFrame F.symm.toAlgHom G⁻¹ = 1 := by
    unfold mapFrame
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [he, principalTransitionKernel_refl]

variable (i : Index m e n) (j : Index m' e n) (k : Index m'' e n)
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (L : PrincipalAmbient I t ≃ₐ[K] PrincipalAmbient H u)
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)
    (D : (Matrix (Fin e) (Fin e) (PrincipalAmbient H u))ˣ)

/-- Two successive basis cuts imply the basis cut for the composite. -/
def principalTransitionSource_comp
    (p : PrincipalTransitionSource i j F G A)
    (q : PrincipalTransitionSource j k L D A)
    (hq : q.val = (principalTransitionPoints i j F G p).val) :
    PrincipalTransitionSource i k (F.trans L) (mapFrame L.toAlgHom G * D) A := by
  refine ⟨p.val,?_⟩
  rw [← principalTransitionKernel_trans, ← principalTransitionPoints_kernel i j F G p, ← hq]
  exact q.property

/-- The normalized chart comparisons satisfy the cocycle on the
intersection of the successive basis cuts. -/
theorem principalTransitionPoints_comp
    (p : PrincipalTransitionSource i j F G A)
    (q : PrincipalTransitionSource j k L D A)
    (hq : q.val = (principalTransitionPoints i j F G p).val) :
    (principalTransitionPoints j k L D q).val =
      (principalTransitionPoints i k (F.trans L) (mapFrame L.toAlgHom G * D)
        (principalTransitionSource_comp i j k F L G D p q hq)).val := by
  apply (principalSupportKernels k H u).injective
  apply Subtype.ext
  rw [principalTransitionPoints_kernel, principalTransitionPoints_kernel, hq,
    principalTransitionPoints_kernel, principalTransitionKernel_trans]
  rfl

end HilbertQuarter.QuotScheme
