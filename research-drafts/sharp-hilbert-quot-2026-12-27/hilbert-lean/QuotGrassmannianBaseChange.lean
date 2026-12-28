import QuotGrassmannianKernels
import BaseChange
import GrassmannianBaseChangeSpan

/-! # Coefficient change of the Grassmannian polynomial kernels -/

noncomputable section
open MvPolynomial
open scoped TensorProduct

namespace HilbertQuarter.QuotScheme
open Monomial PolyModule QuotFunctor
open TensorProduct.AlgebraTensorModule

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] {b q : ℕ} (j : A →ₐ[K] B)

private theorem evaluate_coeff (v : Free A 0 b) :
    j.toLinearMap.rTensor (Fin b → K) (grassmannianEvaluate (K := K) v) =
      grassmannianEvaluate (K := K) (Change.coeff j.toRingHom v) := by
  let F := TensorProduct.piScalarRight K A A (Fin b)
  let G := TensorProduct.piScalarRight K B B (Fin b)
  have h (u : A ⊗[K] (Fin b → K)) (i : Fin b) :
      G (j.toLinearMap.rTensor (Fin b → K) u) i = j (F u i) := by
    induction u using TensorProduct.inductionOn with
    | tmul a u =>
      simp only [F, G, LinearMap.rTensor_tmul, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul, AlgHom.toLinearMap_apply, map_smul]
    | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  apply G.injective
  funext i
  rw [h]
  change j (F (F.symm (fun k => constantCoeff (v k))) i) =
    G (G.symm (fun k => constantCoeff (MvPolynomial.map j.toRingHom (v k)))) i
  rw [F.apply_symm_apply, G.apply_symm_apply]
  exact (constantCoeff_map j.toRingHom (v i)).symm

/-- Coefficient extension of the polynomial kernel induces the standard
Grassmannian base-change map. -/
theorem grassmannianEvaluate_extend (W : Kernel A 0 b)
    (V : Module.Grassmannian A (A ⊗[K] (Fin b → K)) q)
    (hV : V.toSubmodule = W.map (grassmannianEvaluate (K := K))) :
    (Change.extend j.toRingHom W).map (grassmannianEvaluate (K := K)) =
      (Module.Grassmannian.map j V).toSubmodule := by
  unfold Change.extend
  rw [Submodule.map_span, grassmannianMap_span, hV, Submodule.map_coe,
    Set.image_image, Set.image_image]
  apply congrArg (Submodule.span B)
  apply congrArg (fun f : Free A 0 b → B ⊗[K] (Fin b → K) => f '' (W : Set _))
  funext x
  exact (evaluate_coeff j x).symm

end HilbertQuarter.QuotScheme
