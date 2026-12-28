import MeshChartRigidity
import Mathlib.RingTheory.MvPolynomial.Ideal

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

section Coefficients

variable {F : Type} [Field F] {U : Type} [Fintype U] [DecidableEq U] {n d : ℕ}

abbrev JetAlgebra (F U : Type) [Field F] (d : ℕ) :=
  MvPolynomial U F ⧸ (MvPolynomial.idealOfVars U F)^d

def jetExponentVector (b : U → Fin n) : U →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (b i).val)

omit [DecidableEq U] in
theorem jetExponentVector_apply (b : U → Fin n) (i : U) : jetExponentVector b i = (b i).val := by
  simp [jetExponentVector]

omit [DecidableEq U] in
theorem jetExponentVector_injective :
    Function.Injective (jetExponentVector (U := U) (n := n)) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [jetExponentVector_apply] using congrFun (congrArg DFunLike.coe h) i

def jetCoeff (n d : ℕ) : MvPolynomial U F →ₗ[F] (jetExponents U n d → F) where
  toFun f b := f.coeff (jetExponentVector b.val)
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp

theorem jetCoeff_in_power (h : d ≤ n) (f : MvPolynomial U F) :
    jetCoeff n d f = 0 ↔ f ∈ idealOfVars U F ^ d := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro hf a ha
    have hal : (∑ i, a i) < d := by rwa [Finsupp.degree_eq_sum] at ha
    let b (i : U) : Fin n :=
      ⟨a i, (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
        (hal.trans_le h)⟩
    let c : jetExponents U n d := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal⟩⟩
    have he : jetExponentVector b = a := by ext i; simp [jetExponentVector_apply, b]
    have hz := congrFun hf c
    change f.coeff (jetExponentVector b) = 0 at hz
    rwa [he] at hz
  · intro hf
    funext b
    change f.coeff (jetExponentVector b.val) = 0
    apply hf
    rw [Finsupp.degree_eq_sum]
    simpa only [jetExponentVector_apply] using (Finset.mem_filter.mp b.property).2

theorem jetCoeff_surjective (n d : ℕ) : Function.Surjective (jetCoeff (U := U) (F := F) n d) := by
  intro x
  refine ⟨∑ b : jetExponents U n d, MvPolynomial.monomial (jetExponentVector b.val) (x b), ?_⟩
  funext b
  change (∑ i : jetExponents U n d, MvPolynomial.monomial (jetExponentVector i.val) (x i)).coeff
    (jetExponentVector b.val) = x b
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    have he : jetExponentVector i.val ≠ jetExponentVector b.val :=
      jetExponentVector_injective.ne (Subtype.val_injective.ne hi)
    simp [MvPolynomial.coeff_monomial, he]
  · simp

/-- The coefficient space below the jet depth is the actual quotient
of the polynomial algebra by the coordinate ideal power. -/
def jetAlgebraCoeffs (h : d ≤ n) : JetAlgebra F U d ≃ₗ[F] (jetExponents U n d → F) := by
  let f := jetCoeff (U := U) (F := F) n d
  have he : (idealOfVars U F ^ d).restrictScalars F = LinearMap.ker f := by
    ext x
    exact (jetCoeff_in_power h x).symm
  exact (Submodule.quotEquivOfEq _ _ he).trans (f.quotKerEquivOfSurjective (jetCoeff_surjective n d))

end Coefficients
end HilbertQuarter.Box
