import SmoothAffineDescent

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Cardinal

namespace HilbertQuarter.SmoothJets

open FieldPointDimension AffineTest

variable {K S T : Type} [Field K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  {F G : Type} [Field F] [Field G] [Algebra K F] [Algebra K G] {e n : ℕ}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The base change of the chosen affine algebra isomorphism. -/
def affineTensorEquiv (h : S ≃ₐ[K] T) : F ⊗[K] S ≃ₐ[F] F ⊗[K] T :=
  Algebra.TensorProduct.congr (.refl : F ≃ₐ[F] F) h

/-- Coordinatewise transport of the free module over an isomorphism of base
algebras. -/
def affineVectorEquiv (h : S ≃ₐ[K] T) :
    letI := RingHomInvPair.of_ringEquiv (affineTensorEquiv (F := F) h).toRingEquiv
    letI := RingHomInvPair.of_ringEquiv_symm (affineTensorEquiv (F := F) h).toRingEquiv
    (Fin e → F ⊗[K] S) ≃ₛₗ[
      (↑(affineTensorEquiv (F := F) h).toRingEquiv : F ⊗[K] S →+* F ⊗[K] T)]
        (Fin e → F ⊗[K] T) := by
  letI := RingHomInvPair.of_ringEquiv (affineTensorEquiv (F := F) h).toRingEquiv
  letI := RingHomInvPair.of_ringEquiv_symm (affineTensorEquiv (F := F) h).toRingEquiv
  exact {
    toFun v i := affineTensorEquiv h (v i)
    invFun v i := (affineTensorEquiv h).symm (v i)
    left_inv v := funext fun _ => (affineTensorEquiv h).symm_apply_apply _
    right_inv v := funext fun _ => (affineTensorEquiv h).apply_symm_apply _
    map_add' a b := funext fun i => (affineTensorEquiv h).map_add (a i) (b i)
    map_smul' a b := funext fun i => (affineTensorEquiv h).map_mul a (b i) }

abbrev affineKernelOrder (h : S ≃ₐ[K] T) :
    Submodule (F ⊗[K] S) (Fin e → F ⊗[K] S) ≃o
      Submodule (F ⊗[K] T) (Fin e → F ⊗[K] T) :=
  Submodule.orderIsoMapComap (affineVectorEquiv (F := F) (e := e) h)

private def kernelScalarEquiv (h : S ≃ₐ[K] T) (W : Submodule (F ⊗[K] S) (Fin e → F ⊗[K] S)) :
    ((Fin e → F ⊗[K] S) ⧸ W) ≃ₗ[F] ((Fin e → F ⊗[K] T) ⧸ affineKernelOrder h W) :=
  quotientBaseLinearEquiv (K := F) (M := Fin e → F ⊗[K] S) (N := Fin e → F ⊗[K] T)
    (affineTensorEquiv h) (affineVectorEquiv (F := F) (e := e) h) W

/-- The length-`n` stable kernels are preserved by the affine algebra isomorphism. -/
def affineKernelPointEquiv (h : S ≃ₐ[K] T) :
    AffineKernelPoint K S e n F ≃ AffineKernelPoint K T e n F :=
  Equiv.subtypeEquiv (affineKernelOrder h).toEquiv fun W => by
    let E := kernelScalarEquiv h W
    exact ⟨fun hW => by
      let : Module.Finite F ((Fin e → F ⊗[K] S) ⧸ W) := hW.1
      exact ⟨Module.Finite.equiv E,E.finrank_eq.symm.trans hW.2⟩,
      fun hW => by
        let : Module.Finite F ((Fin e → F ⊗[K] T) ⧸ affineKernelOrder h W) := hW.1
        exact ⟨Module.Finite.equiv E.symm,E.finrank_eq.trans hW.2⟩⟩

private theorem affineTensorEquiv_coefficientMap (h : S ≃ₐ[K] T) (j : F →ₐ[K] G)
    (p : F ⊗[K] S) :
    affineTensorEquiv h (coefficientMap j p) = coefficientMap j (affineTensorEquiv h p) := by
  induction p using TensorProduct.inductionOn with
  | tmul a s => simp [affineTensorEquiv, coefficientMap]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem affineVectorEquiv_coefficientVector (h : S ≃ₐ[K] T) (j : F →ₐ[K] G)
    (p : Fin e → F ⊗[K] S) :
    affineVectorEquiv (F := G) (e := e) h (coefficientVector (S := S) j p) =
      coefficientVector (S := T) j (affineVectorEquiv (F := F) h p) :=
  funext fun i => affineTensorEquiv_coefficientMap h j (p i)

/-- Algebra transport carries an extended kernel to the extension of its
transport, using the actual coefficient-vector span. -/
theorem affineKernelOrder_coefficient_span (h : S ≃ₐ[K] T) (j : F →ₐ[K] G)
    (W : Submodule (F ⊗[K] S) (Fin e → F ⊗[K] S))
    (W' : Submodule (G ⊗[K] S) (Fin e → G ⊗[K] S))
    (hW : W'.restrictScalars G = Submodule.span G (coefficientVector j '' (W : Set _))) :
    (affineKernelOrder h W').restrictScalars G =
      Submodule.span G (coefficientVector j '' (affineKernelOrder h W : Set _)) := by
  let f := baseLinearEquiv (K := G) (affineTensorEquiv h)
    (affineVectorEquiv (e := e) (F := G) h)
  have he : (affineKernelOrder h W').restrictScalars G =
      (W'.restrictScalars G).map f.toLinearMap := by
    ext y
    constructor <;> rintro ⟨x,hx,rfl⟩ <;> exact ⟨x,hx,rfl⟩
  rw [he, hW, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨affineVectorEquiv h p,⟨p,hp,rfl⟩,(affineVectorEquiv_coefficientVector h j p).symm⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,affineVectorEquiv_coefficientVector h j p⟩

/-- The natural point classification for the two affine algebras gives a
field-natural equivalence between their representing schemes. -/
def representsAffineKernelEquiv {X Y : Scheme.{0}} {f : X ⟶ affine K} {g : Y ⟶ affine K}
    (D : RepresentsAffineKernels (S := S) f e n) (E : RepresentsAffineKernels (S := T) g e n)
    (h : S ≃ₐ[K] T) : Points f F ≃ Points g F :=
  (D.point F).trans ((affineKernelPointEquiv h).trans (E.point F).symm)

theorem representsAffineKernelEquiv_natural {X Y : Scheme.{0}} {f : X ⟶ affine K}
    {g : Y ⟶ affine K}
    (D : RepresentsAffineKernels (S := S) f e n) (E : RepresentsAffineKernels (S := T) g e n)
    (h : S ≃ₐ[K] T) (j : F →ₐ[K] G) (p : Points f F) :
    representsAffineKernelEquiv D E h (changeField j p) =
      changeField j (representsAffineKernelEquiv D E h p) := by
  apply (E.point G).injective
  apply Subtype.ext
  apply Submodule.restrictScalars_injective G (G ⊗[K] T) (Fin e → G ⊗[K] T)
  rw [E.natural]
  have hG : E.point G (representsAffineKernelEquiv D E h (changeField j p)) =
      affineKernelPointEquiv h (D.point G (changeField j p)) := Equiv.apply_symm_apply _ _
  have hF : E.point F (representsAffineKernelEquiv D E h p) =
      affineKernelPointEquiv h (D.point F p) := Equiv.apply_symm_apply _ _
  rw [hG, hF]
  exact affineKernelOrder_coefficient_span h j _ _ (D.natural F G j p)

private theorem finiteBound_iff_of_natural {X Y : Scheme.{0}} {f : X ⟶ affine K}
    {g : Y ⟶ affine K} (X₀ : AffinePresentation f) (Y₀ : AffinePresentation g)
    (E : ∀ (F : Type) [Field F] [Algebra K F], Points f F ≃ Points g F)
    (naturality : ∀ (F G : Type) [Field F] [Field G] [Algebra K F] [Algebra K G]
      (j : F →ₐ[K] G) (p : Points f F), E G (changeField j p) = changeField j (E F p))
    (b : ℕ) :
    topologicalKrullDim X ≤ (b : WithBot ℕ∞) ↔ topologicalKrullDim Y ≤ (b : WithBot ℕ∞) := by
  rw [X₀.dim_le_iff_descendsAfterExtension,Y₀.dim_le_iff_descendsAfterExtension]
  constructor
  · intro h F _ _ p
    obtain ⟨G,_,_,i,L,_,_,j,q,hL,hq⟩ := h F ((E F).symm p)
    refine ⟨G,inferInstance,inferInstance,i,L,inferInstance,inferInstance,j,E L q,hL,?_⟩
    rw [← naturality, hq, naturality, Equiv.apply_symm_apply]
  · intro h F _ _ p
    obtain ⟨G,_,_,i,L,_,_,j,q,hL,hq⟩ := h F (E F p)
    refine ⟨G,inferInstance,inferInstance,i,L,inferInstance,inferInstance,j,(E L).symm q,hL,
      (E G).injective ?_⟩
    rw [naturality, naturality, Equiv.apply_symm_apply, hq]

private theorem fieldPointExists_iff_dim_nonneg {X : Scheme.{0}} {f : X ⟶ affine K}
    (D : AffinePresentation f) :
    (∃ (F : Type) (_ : Field F) (_ : Algebra K F), Nonempty (Points f F)) ↔
      (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [D.dim_eq]
  constructor
  · rintro ⟨L,_,_,p⟩
    obtain ⟨i,g,_⟩ := D.factor p.some
    let : Algebra K (D.ring i) := D.chartAlgebra i
    let : Algebra.FiniteType K (D.ring i) := D.chart_finiteType i
    exact (AffineRank.le_of_point g (show (0 : Cardinal) ≤ _ from by simp)).trans (le_iSup (fun j : D.I => ringKrullDim (D.ring j)) i)
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, (0 : WithBot ℕ∞) ≤ ringKrullDim (D.ring i) := by
      by_contra! hn
      have he (i : D.I) : ringKrullDim (D.ring i) = ⊥ :=
        Order.krullDim_eq_bot_iff.mpr
          (not_nonempty_iff.mp (mt Order.krullDim_nonneg_iff.mpr (not_le_of_gt (hn i))))
      rw [show (⨆ i, ringKrullDim (D.ring i)) = ⊥ from iSup_eq_bot.mpr he] at h
      exact WithBot.natCast_ne_bot 0 (le_bot_iff.mp h)
    let : Algebra K (D.ring i) := D.chartAlgebra i
    let : Algebra.FiniteType K (D.ring i) := D.chart_finiteType i
    obtain ⟨L,_,_,g,_⟩ := AffineRank.point_of_le K hi
    exact ⟨L,inferInstance,inferInstance,⟨D.realize i g⟩⟩

private theorem dim_le_of_upperBounds {a b : WithBot ℕ∞}
    (hbot : (0 : WithBot ℕ∞) ≤ a → (0 : WithBot ℕ∞) ≤ b)
    (hn : ∀ n : ℕ, b ≤ (n : WithBot ℕ∞) → a ≤ (n : WithBot ℕ∞)) : a ≤ b := by
  cases b with
  | bot =>
    cases a with
    | bot => rfl
    | coe a =>
      exact False.elim (WithBot.natCast_ne_bot 0
        (le_bot_iff.mp (hbot (WithBot.coe_le_coe.mpr (by simp)))))
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => exact le_top
    | coe n => exact hn n le_rfl

/-- The dimensions of two actual affine atlases agree when their field points
classify the same stable kernels under an affine algebra isomorphism. -/
theorem representedKernel_dimension_eq {X Y : Scheme.{0}} {f : X ⟶ affine K}
    {g : Y ⟶ affine K} (X₀ : AffinePresentation f) (Y₀ : AffinePresentation g)
    (D : RepresentsAffineKernels (S := S) f e n) (E : RepresentsAffineKernels (S := T) g e n)
    (h : S ≃ₐ[K] T) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  let φ (L : Type) [Field L] [Algebra K L] : Points f L ≃ Points g L :=
    representsAffineKernelEquiv D E h
  have hbound := finiteBound_iff_of_natural X₀ Y₀ φ
    (fun _ _ _ _ _ _ j p => representsAffineKernelEquiv_natural D E h j p)
  have hnonempty : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X ↔
      (0 : WithBot ℕ∞) ≤ topologicalKrullDim Y := by
    rw [← fieldPointExists_iff_dim_nonneg X₀, ← fieldPointExists_iff_dim_nonneg Y₀]
    exact ⟨fun ⟨L,_,_,p⟩ => ⟨L,inferInstance,inferInstance,⟨φ L p.some⟩⟩,
      fun ⟨L,_,_,p⟩ => ⟨L,inferInstance,inferInstance,⟨(φ L).symm p.some⟩⟩⟩
  exact le_antisymm (dim_le_of_upperBounds hnonempty.mp fun n => (hbound n).mpr)
    (dim_le_of_upperBounds hnonempty.mpr fun n => (hbound n).mp)

end HilbertQuarter.SmoothJets
