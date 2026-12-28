import MeshChartRigidity
import JetCoefficientAlgebra

/-!
# The ideal-power quotients underlying chart jets

The matrix word tail is exactly the image of the corresponding power
of the coordinate ideal in the free polynomial module. A single
truncated polynomial algebra has the expected coefficient basis.
-/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Monomial Jets Module MvPolynomial
attribute [local instance] varType

section Chart

variable {F : Type} [Field F] {m e n : ℕ}
  (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
  (hx : Normal L n true (ops L x) (generators L x))

private theorem chartTail_apply (d : ℕ) (i : Var m) {v : Space L F}
    (hv : v ∈ chartTail L x d) : ops L x i v ∈ chartTail L x d := by
  have hle : chartTail L x d ≤ (chartTail L x d).comap (ops L x i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,w,h,rfl⟩
    exact Submodule.subset_span ⟨j,i::w,by simp; omega,rfl⟩
  exact hle hv

include hx in
private theorem chartTail_rep (d : ℕ) (f : PolyModule.Pol F m) {v : Space L F}
    (hv : v ∈ chartTail L x d) : PolyModule.rep (ops L x) hx.1 f v ∈ chartTail L x d := by
  induction f using MvPolynomial.induction_on generalizing v with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (chartTail L x d).smul_mem a hv
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (chartTail L x d).add_mem (hp hv) (hq hv)
  | mul_X f i ih =>
    rw [map_mul, mul_apply_eq_comp, PolyModule.rep_X]
    exact ih (chartTail_apply L d i hv)

private theorem vector_in_power {d : ℕ} (j : Fin e) (w : List (Var m)) (hw : d ≤ w.length) :
    PolyModule.vector F j w ∈ PolyModule.power F m e d := by
  induction w with
  | nil =>
    have he : d = 0 := by simpa using hw
    subst d
    exact (PolyModule.power_le _ _).mp le_rfl j [] rfl
  | cons i w ih =>
    by_cases he : (i::w).length = d
    · exact (PolyModule.power_le _ _).mp le_rfl j _ he
    · rw [PolyModule.vector]
      exact (PolyModule.power F m e d).smul_mem _ (ih (by simp at hw he; omega))

/-- The jet tail consists of the images of the ideal power times the
free generating module. -/
theorem chartTail_eq_power (d : ℕ) :
    chartTail L x d =
      ((PolyModule.power F m e d).restrictScalars F).map
        (PolyModule.read (ops L x) hx.1 (generators L x)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,w,hw,rfl⟩
    exact ⟨_, vector_in_power j w hw, PolyModule.read_vector _ _ _ _ _⟩
  · rw [Submodule.map_le_iff_le_comap]
    let P : PolyModule.Kernel F m e :=
      { carrier := {v | PolyModule.read (ops L x) hx.1 (generators L x) v ∈ chartTail L x d}
        zero_mem' := by simp
        add_mem' := fun {v w} hv hw => by
          change PolyModule.read _ _ _ (v+w) ∈ chartTail L x d
          rw [map_add]
          exact (chartTail L x d).add_mem hv hw
        smul_mem' := fun f v hv => by
          change PolyModule.read _ _ _ (f • v) ∈ chartTail L x d
          rw [PolyModule.read_smul]
          exact chartTail_rep L hx d f hv }
    have hP : PolyModule.power F m e d ≤ P := (PolyModule.power_le _ _).mpr (fun j w hw => by
      change PolyModule.read (ops L x) hx.1 (generators L x) _ ∈ chartTail L x d
      rw [PolyModule.read_vector]
      exact Submodule.subset_span ⟨j,w,hw.ge,rfl⟩)
    exact fun z hz => hP hz

end Chart

end HilbertQuarter.Box
