import JetCoefficientAlgebra
import ChartRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Exact counts of truncated exponents and homogeneous layers -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open Monomial ChartRing
attribute [local instance] varType

/-- The variables in the coordinate presentation are indexed by `Fin (m+1)`. -/
def order (m : ℕ) : Var m ≃ Fin (m+1) := Fintype.equivFinOfCardEq (var_card m)
end HilbertQuarter.Box

namespace HilbertQuarter.Box
open Monomial ChartRing Finset Lower
attribute [local instance] varType

private def monCoords : (m : ℕ) → Mon m ≃ (Fin (m+1) → ℕ)
  | 0 =>
    { toFun := fun x => match x with | .last a => fun _ => a
      invFun := fun f => .last (f 0)
      left_inv := by intro x; cases x; rfl
      right_inv := by intro f; funext i; fin_cases i; rfl }
  | m+1 =>
    { toFun := fun x => match x with | .cons a y => Fin.cons a (monCoords m y)
      invFun := fun f => .cons (f 0) ((monCoords m).symm (fun i => f i.succ))
      left_inv := by
        intro x
        cases x with
        | cons a x =>
          change Mon.cons (Fin.cons (α := fun _ => ℕ) a (monCoords m x) 0)
            ((monCoords m).symm (fun i => Fin.cons (α := fun _ => ℕ) a (monCoords m x) i.succ)) = .cons a x
          simp
      right_inv := by
        intro f
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · change Fin.cons (α := fun _ => ℕ) (f 0) (monCoords m ((monCoords m).symm (fun i => f i.succ))) j.succ = _
          rw [Fin.cons_succ,Equiv.apply_symm_apply] }

private theorem monCoords_degree {m : ℕ} (a : Mon m) :
    (∑ i, monCoords m a i) = deg a := by
  induction a with
  | last a => simp [monCoords,deg]
  | cons a b ih => rw [Fin.sum_univ_succ]; simp [monCoords,deg,ih]

private def homogeneousMon (m d : ℕ) :
    {a : Mon m // deg a = d} ≃ Fin (layer m d) where
  toFun a := ⟨code a.val,by simpa only [a.property] using (Monomial.rank a.val).1⟩
  invFun i := ⟨decode m d i,(unrank m d i i.isLt).1⟩
  left_inv a := Subtype.ext (by simpa only [a.property] using (Monomial.rank a.val).2)
  right_inv i := Fin.ext (unrank m d i i.isLt).2

private def addSlack (m t : ℕ) (ht : 0 < t) :
    jetExponents (Var m) t t ≃ {a : Fin (m+2) → ℕ // (∑ i, a i) = t-1} := by
  let f (b : jetExponents (Var m) t t) (i : Fin (m+1)) := (b.val ((order m).symm i)).val
  have hsum (b : jetExponents (Var m) t t) : (∑ i, f b i) = ∑ j, (b.val j).val :=
    Fintype.sum_equiv (order m).symm _ _ (fun _ => rfl)
  have hdeg (b : jetExponents (Var m) t t) : (∑ i, f b i) ≤ t-1 := by
    rw [hsum]
    exact Nat.le_sub_one_of_lt (mem_filter.mp b.property).2
  let g (a : {a : Fin (m+2) → ℕ // (∑ i, a i) = t-1}) (j : Var m) : Fin t :=
    ⟨a.val ((order m j).succ), by
      have h : a.val ((order m j).succ) ≤ ∑ i, a.val i :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
      rw [a.property] at h
      omega⟩
  have hgt (a : {a : Fin (m+2) → ℕ // (∑ i, a i) = t-1}) : (∑ j, (g a j).val) < t := by
    have h := a.property
    rw [Fin.sum_univ_succ] at h
    have he : (∑ j, (g a j).val) = ∑ i : Fin (m+1), a.val i.succ :=
      Fintype.sum_equiv (order m) _ _ (fun _ => rfl)
    omega
  refine
    { toFun := fun b => ⟨Fin.cons ((t-1) - ∑ i, f b i) (f b),?_⟩
      invFun := fun a => ⟨g a,mem_filter.mpr ⟨mem_univ _,hgt a⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact Nat.sub_add_cancel (hdeg _)
  · intro b
    apply Subtype.ext
    funext j
    apply Fin.ext
    change f b (order m j) = (b.val j).val
    simp [f]
  · intro a
    apply Subtype.ext
    funext i
    have ht' : ∑ j : Fin (m+1), f ⟨g a,mem_filter.mpr ⟨mem_univ _,hgt a⟩⟩ j = ∑ j : Fin (m+1), a.val j.succ := by
      apply sum_congr rfl
      intro j _
      simp [f,g]
    refine Fin.cases ?_ (fun j => ?_) i
    · change (t-1) - (∑ j, f ⟨g a,mem_filter.mpr ⟨mem_univ _,hgt a⟩⟩ j) = a.val 0
      rw [ht']
      have hh := a.property
      rw [Fin.sum_univ_succ] at hh
      omega
    · change f ⟨g a,mem_filter.mpr ⟨mem_univ _,hgt a⟩⟩ j = a.val j.succ
      simp [f,g]

/-- The number of monomials strictly below depth `t` is the layer count
in one additional variable at total degree `t-1`. -/
theorem jetExponents_card_exact (m t : ℕ) (ht : 0 < t) :
    (jetExponents (Var m) t t).card = layer (m+1) (t-1) := by
  let b : {a : Mon (m+1) // deg a = t-1} ≃
      {a : Fin (m+2) → ℕ // (∑ i, a i) = t-1} :=
    (monCoords (m+1)).subtypeEquiv (fun a => monCoords_degree a ▸ Iff.rfl)
  have h := Fintype.card_congr ((addSlack m t ht).trans (b.symm.trans (homogeneousMon (m+1) (t-1))))
  simpa only [Fintype.card_coe,Fintype.card_fin] using h

/-- Consecutive jet depths differ by one homogeneous layer. -/
theorem jetExponents_card_difference (m t : ℕ) :
    (jetExponents (Var m) (t+1) (t+1)).card = (jetExponents (Var m) t t).card + layer m t := by
  cases t with
  | zero =>
    rw [jetExponents_card_exact m 1 (by omega)]
    have hz : (jetExponents (Var m) 0 0).card = 0 := by simp [jetExponents]
    rw [hz]
    cases m <;> simp [layer]
  | succ t =>
    rw [jetExponents_card_exact m _ (by omega),jetExponents_card_exact m _ (by omega)]
    simp only [Nat.succ_sub_one]
    exact (layer.eq_3 m t).trans (Nat.add_comm _ _)

end HilbertQuarter.Box
