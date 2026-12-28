import MeshSplitSpecialization
import MeshSupportCharts

/-! # Matrix certificate of a geometric chart summand -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.SplitSpecialization
open Jets Monomial ChartRing ChartPoints MatrixChart Matrix MeshSupport
attribute [local instance] varType

variable {m e n : ℕ} (L Q : Frame m e) [Finite (Col L)] [Finite (Col Q)]
local instance {W : Frame m e} [Finite (Col W)] : Fintype (Col W) := Fintype.ofFinite _

variable {F : Type} [Field F]

theorem toMatrix_ops (x : Cell L → F) (i : Var m) :
    (ops L x i).toMatrix' = actionMatrix L x i := by
  ext a b
  rw [LinearMap.toMatrix'_apply,← Pi.basisFun_apply]
  exact congrFun (on_basis L x i b) a

theorem toMatrix_shifted (x : Cell L → F) (p : Var m → F) (i : Var m) :
    LinearMap.toMatrix' (ops L x i + p i • LinearMap.id) = shiftedMatrix L x p i := by
  simp [shiftedMatrix,toMatrix_ops,LinearMap.toMatrix'_id]

variable [IsAlgClosed F] {x : Cell L → F}
  (hx : Normal L n false (ops L x) (generators L x))
  (p : Point (ops L x)) (y : Cell Q → F) (g : block (ops L x) p ≃ₗ[F] Space Q F)

def pointData : SplitData L Q F where
  entries := y
  support := p.val
  embed := ((block (ops L x) p).subtype.comp g.symm.toLinearMap).toMatrix'
  retract := (g.toLinearMap.comp ((LinearMap.proj p).comp (split (ops L x) hx.1).toLinearMap)).toMatrix'

theorem pointData_split
    (hop : ∀ i a, g (restrictBlock (ops L x) hx.1 p i a) = ops Q y i (g a) + p.val i • g a)
    (hgen : ∀ k, g (projected (ops L x) (generators L x) hx.1 p k) = generators Q y k) :
    IsSplit L Q x (pointData L Q hx p y g) := by
  let T := ops L x
  let E := (block T p).subtype.comp g.symm.toLinearMap
  let R := g.toLinearMap.comp ((LinearMap.proj p).comp (split T hx.1).toLinearMap)
  let A (i : Var m) : Module.End F (Space Q F) := ops Q y i + p.val i • LinearMap.id
  have hA i : (A i).toMatrix' = shiftedMatrix Q y p.val i := toMatrix_shifted Q y p.val i
  have hT i : (T i).toMatrix' = actionMatrix L x i := toMatrix_ops L x i
  refine ⟨?_,?_,?_,?_⟩
  · change R.toMatrix' * E.toMatrix' = 1
    rw [← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro a
    have h := congrArg (fun b => g (split T hx.1 b p)) (split_symm_single T hx.1 p (g.symm a))
    change g (split T hx.1 (g.symm a : Space L F) p) = a
    simpa only [LinearEquiv.apply_symm_apply,Pi.single_eq_same] using h.symm
  · intro i
    change actionMatrix L x i * E.toMatrix' = E.toMatrix' * shiftedMatrix Q y p.val i
    rw [← hT,← hA,← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro a
    have h : g.symm (A i a) = restrictBlock T hx.1 p i (g.symm a) := by
      apply g.injective
      rw [LinearEquiv.apply_symm_apply,hop]
      simp [A]
    change T i (g.symm a : Space L F) = (g.symm (A i a) : Space L F)
    rw [h]
    rfl
  · intro i
    change R.toMatrix' * actionMatrix L x i = shiftedMatrix Q y p.val i * R.toMatrix'
    rw [← hT,← hA,← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro a
    change g (split T hx.1 (T i a) p) = A i (g (split T hx.1 a p))
    rw [split_intertwines,hop]
    rfl
  · intro k
    change R.toMatrix' *ᵥ generators L x k = _
    rw [LinearMap.toMatrix'_mulVec]
    exact hgen k

end HilbertQuarter.SplitSpecialization
