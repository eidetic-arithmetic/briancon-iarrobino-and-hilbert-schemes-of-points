import BoxPunctual
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# The exact rectangular model of a punctual quotient

Cayley-Hamilton charges no parameters at zero. We use the canonical
kernel of the word map, so its jet ranks are intrinsic to the quotient.
-/
noncomputable section
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Monomial Jets Plucker Module Matrix
attribute [local instance] varType
open scoped Classical
variable {K F : Type} [Field K] [Field F] [Algebra K F] {m e n : ℕ}
    (L : Frame m e) [Finite (Col L)] (hv : Valid L n) {x : Cell L → F}
    (hx : Normal L n true (ops L x) (generators L x))

include hx in
theorem vanishes (j : Fin e) (w : List (Var m)) (hw : n ≤ w.length) :
    applyWord (ops L x) (generators L x j) w = 0 := by
  induction w with
  | nil => exact hx.2.2 rfl j [] (by simp at hw; simp [hw])
  | cons i w ih =>
    rcases hw.eq_or_lt with he | hl
    · exact hx.2.2 rfl j _ he.symm
    rw [applyWord,ih (by rw [List.length_cons] at hl; omega),map_zero]

include hx in
theorem nilpotent (i : Var m) : IsNilpotent (ops L x i) := by
  refine ⟨n,(ChartPoints.basis L F).ext fun a => ?_⟩
  have he (k : ℕ) : (ops L x i ^ k) (ChartPoints.basis L F a) =
      applyWord (ops L x) (generators L x a.val.2)
        (List.replicate k i ++ word a.val.1) := by
    induction k with
    | zero => simpa only [List.replicate_zero,List.nil_append,pow_zero,one_apply_eq_self]
        using (hx.2.1 a).symm
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,List.replicate_succ,List.cons_append,applyWord]
  rw [he,vanishes L hx _ _ (by simp)]
  rfl

include hx hv in
theorem coefficients_zero : coefficients (ops L x) n = 0 := by
  let _ := colType L hv
  have hd : finrank F (Space L F) = n :=
    (finrank_pi (R := F) (ι := Col L)).trans (col_card L hv)
  funext a
  rw [coefficients,(nilpotent L hx a.1).charpoly_eq_X_pow_finrank,hd,
    Polynomial.coeff_X_pow,ite_eq_right a.2.isLt.ne,neg_zero]
  rfl

variable [NeZero n]

def kernelAt (hx : Normal L n true (ops L x) (generators L x)) :=
  LinearMap.ker (read (ops L x) hx.1 (generators L x) n)

include hv hx in
theorem punctual_record (K : Type) [Field K] [Algebra K F] :
    Kept (nil F (Var m) e n) (kernelAt L hx) ∧
      n + finrank F (kernelAt L hx) = Fintype.card (Idx (Var m) e n) ∧
      Parameters.count K x ≤ cost K (kernelAt L hx) := by
  let _ := colType L hv
  let T := ops L x
  let v := generators L x
  let R := read T hx.1 v n
  let W := kernelAt L hx
  have hd : finrank F (Space L F) = n :=
    (finrank_pi (R := F) (ι := Col L)).trans (col_card L hv)
  let z : Col L → Idx (Var m) e n → F :=
    fun a => liftWord (coefficients T n) a.val.2 (word a.val.1)
  have hz (a : Col L) : R (z a) = Pi.basisFun F (Col L) a :=
    (lift_read T hx.1 v hd _ _).trans (hx.2.1 a)
  have hc : coefficients T n = 0 := coefficients_zero L hv hx
  refine ⟨?_,?_,?_⟩
  · intro i y hy
    change R y = 0 at hy
    change R (shift e (0 : Var m × Fin n → F) i *ᵥ y) = 0
    rw [← hc,show R = _ from rfl,compatible T hx.1 v hd,show read T hx.1 v n y = 0 from hy,
      map_zero]
  · exact (congrArg (· + finrank F W) (col_card L hv).symm).trans (codim R z hz)
  · let E := Parameters.generated K (code W)
    have hm (a) : coefficients T n a ∈ E := by rw [hc]; exact E.zero_mem
    have hv' (a i) : z a i ∈ E := word_mem E hm _ _ _
    have H (j w b) : applyWord T (v j) w b ∈ E := by
      rw [← lift_read T hx.1 v hd]
      exact read_mem E R z hz (over K W) hv' _ (word_mem E hm _ _) b
    apply Parameters.rational
    rintro ⟨j|⟨i,a⟩,b⟩
    · exact H j [] b
    · have hr := H a.val.2 (i :: word a.val.1) b
      unfold T v at hr
      rw [applyWord,hx.2.1,ChartPoints.on_basis] at hr
      exact hr

end HilbertQuarter.Box
