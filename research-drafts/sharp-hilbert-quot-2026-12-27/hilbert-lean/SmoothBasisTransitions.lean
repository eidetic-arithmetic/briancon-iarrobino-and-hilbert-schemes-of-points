import SmoothBundleFrameChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Comparing kernels in two actual bundle bases -/

noncomputable section
open scoped Classical TensorProduct

namespace HilbertQuarter.SmoothJets

universe u
open Matrix Module

variable {K S A M : Type u} [CommRing K] [CommRing S] [CommRing A]
  [Algebra K S] [Algebra K A] [AddCommGroup M] [Module S M] {e : ℕ}

/-- The transition matrix taking `c`-coordinates to `b`-coordinates. -/
def basisFrameTransition (b c : Basis (Fin e) S M) : (Matrix (Fin e) (Fin e) S)ˣ := by
  let E := c.equivFun.symm.trans b.equivFun
  refine ⟨LinearMap.toMatrix' E.toLinearMap,LinearMap.toMatrix' E.symm.toLinearMap,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have h : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext E.apply_symm_apply
    rw [h,LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have h : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id :=
      LinearMap.ext E.symm_apply_apply
    rw [h,LinearMap.toMatrix'_id]

@[simp] theorem basisFrameTransition_entry (b c : Basis (Fin e) S M) (i j : Fin e) :
    (basisFrameTransition b c).val i j = b.repr (c j) i := by
  change LinearMap.toMatrix' (c.equivFun.symm.trans b.equivFun).toLinearMap i j = _
  rw [LinearMap.toMatrix'_apply]
  have h : c.equivFun.symm (Pi.single j 1) = c j := by simp [Basis.equivFun_symm_apply]
  change b.equivFun (c.equivFun.symm (Pi.single j 1)) i = _
  rw [h]
  rfl

/-- Three bases give the usual cocycle for the actual transition matrices. -/
theorem basisFrameTransition_trans (b c d : Basis (Fin e) S M) :
    basisFrameTransition b d = basisFrameTransition b c * basisFrameTransition c d := by
  apply Units.ext
  change LinearMap.toMatrix' (d.equivFun.symm.trans b.equivFun).toLinearMap =
    LinearMap.toMatrix' (c.equivFun.symm.trans b.equivFun).toLinearMap *
      LinearMap.toMatrix' (d.equivFun.symm.trans c.equivFun).toLinearMap
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change b.equivFun (d.equivFun.symm v) =
    b.equivFun (c.equivFun.symm (c.equivFun (d.equivFun.symm v)))
  rw [LinearEquiv.symm_apply_apply]

section BaseChange

local instance : Algebra S (A ⊗[K] S) := Algebra.TensorProduct.rightAlgebra

set_option maxHeartbeats 850000 in
/-- The matrix of a ground-algebra basis change acts by the actual change
of coordinates in the pulled-back bundle. -/
theorem frameVector_basisChange (b c : Basis (Fin e) S M) (v : AffineFree K S A e) :
    frameVector (basisFrameTransition b c) v =
      (b.baseChange (A ⊗[K] S)).equivFun ((c.baseChange (A ⊗[K] S)).equivFun.symm v) := by
  let b' := b.baseChange (A ⊗[K] S)
  let c' := c.baseChange (A ⊗[K] S)
  have h : (frameVector (K := K) (A := A) (basisFrameTransition b c)).toLinearMap =
      (c'.equivFun.symm.trans b'.equivFun).toLinearMap := by
    apply (Pi.basisFun (A ⊗[K] S) (Fin e)).ext
    intro j
    rw [Pi.basisFun_apply]
    funext i
    change frameVector (basisFrameTransition b c) (Pi.single j 1) i =
      b'.equivFun (c'.equivFun.symm (Pi.single j 1)) i
    rw [frameVector_apply, Matrix.mulVec_single_one]
    have h' : c'.equivFun.symm (Pi.single j 1) = (1 : A ⊗[K] S) ⊗ₜ[S] c j := by
      calc
        _ = c' j := by simp [Basis.equivFun_symm_apply]
        _ = _ := Basis.baseChange_apply (A ⊗[K] S) c j
    rw [h']
    change (tensorFrame (K := K) (A := A) (basisFrameTransition b c) : Matrix _ _ _) i j =
      (b.baseChange (A ⊗[K] S)).repr ((1 : A ⊗[K] S) ⊗ₜ[S] c j) i
    rw [tensorFrame_entry, basisFrameTransition_entry, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    rfl
  exact LinearMap.congr_fun h v

/-- Express an actual kernel of the pulled-back bundle in a chosen basis. -/
def kernelInBundleBasis (b : Basis (Fin e) S M)
    (W : Submodule (A ⊗[K] S) ((A ⊗[K] S) ⊗[S] M)) :
    Submodule (A ⊗[K] S) (AffineFree K S A e) :=
  W.comap (b.baseChange (A ⊗[K] S)).equivFun.symm.toLinearMap

/-- The abstract frame transition identifies the two coordinate kernels
of the very same quotient of the pulled-back bundle. -/
theorem kernelInBundleBasis_reframe (b c : Basis (Fin e) S M)
    (W : Submodule (A ⊗[K] S) ((A ⊗[K] S) ⊗[S] M)) :
    kernelInBundleBasis c W = reframeKernel (basisFrameTransition b c) (kernelInBundleBasis b W) := by
  ext v
  change (c.baseChange (A ⊗[K] S)).equivFun.symm v ∈ W ↔
    (b.baseChange (A ⊗[K] S)).equivFun.symm (frameVector (basisFrameTransition b c) v) ∈ W
  rw [frameVector_basisChange, LinearEquiv.symm_apply_apply]

end BaseChange

end HilbertQuarter.SmoothJets
