import KrullChart
import WordFiltration
import QuotientDimension
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The affine matrix chart rings

There is one variable for each entry of a generator or a multiplication
matrix. The ideal imposes commutation, normalization on a monomial basis,
and, in the punctual chart, annihilation by all words of length n.
-/

noncomputable section

namespace HilbertQuarter.ChartRing
open Monomial MatrixChart Jets Chart Dimension KrullChart MvPolynomial
variable {m e n : ℕ} {K : Type} [Field K] (L : Frame m e)

structure Valid (n : ℕ) : Prop where
  ordinary : MatrixChart.ordinary L
  size : L.basis.length = n
  unique : L.basis.Nodup
  all : ∀ x, x ∈ L.basis

def varNext : Var (m+1) ≃ Option (Var m) where
  toFun
    | .first => none
    | .rest i => some i
  invFun
    | none => .first
    | some i => .rest i
  left_inv i := by cases i <;> rfl
  right_inv i := by cases i <;> rfl

@[instance_reducible] def varType : (m : ℕ) → Fintype (Var m)
  | 0 => ⟨{Var.last}, fun i => by cases i; simp⟩
  | m+1 =>
    letI := varType m
    Fintype.ofEquiv (Option (Var m)) varNext.symm

attribute [local instance] varType

theorem var_card (m : ℕ) : Fintype.card (Var m) = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Fintype.card_congr varNext,Fintype.card_option,ih]

@[instance_reducible] def colType (h : Valid L n) : Fintype (Col L) := by
  classical
  exact Fintype.ofList L.basis h.all

theorem col_card (h : Valid L n) [Fintype (Col L)] : Fintype.card (Col L) = n := by
  classical
  have hu : (Finset.univ : Finset (Col L)) = L.basis.toFinset :=
    Finset.ext fun i => by simp [h.all]
  rw [Fintype.card,hu,List.toFinset_card_of_nodup h.unique,h.size]

theorem cell_card (h : Valid L n) : Nat.card (Cell L) = (e+(m+1)*n)*n := by
  let _ := colType L h
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_prod, var_card, col_card L h, Fintype.card_fin]

def action (x : Cell L → K) (i : Var m) : (Col L → K) →ₗ[K] (Col L → K) where
  toFun := mulRow L x i
  map_add' v w := by
    simpa [Pi.add_def] using Commuting.distribute L x i 1 v w
  map_smul' a v := by
    simpa [Commuting.zero,Pi.smul_def] using
      Commuting.distribute L x i a v (fun _ => 0)

theorem deg_run (w : List (Var m)) : deg (run w) = w.length := by
  induction w with
  | nil => exact Commuting.origin_deg m
  | cons i w ih =>
    change deg (step i (run w)) = w.length+1
    rw [rise, ih]

theorem act_term (x : Cell L → K) {p : Bool} (hx : equations L p x)
    (j : Fin e) (w : List (Var m)) (c : Col L) :
    (evalTerm L (run w,j) c).atPt x = Commuting.act L x j w c :=
  congrFun (Commuting.independent L x hx j _ _ w (le_refl _)
    (Classical.choose_spec (reached (run w)))) c

theorem vanishing (h : Valid L n) (x : Cell L → K) (hx : equations L true x) :
    ∀ j w, n ≤ w.length → Commuting.act L x j w = 0 := by
  let _ := colType L h
  have hdim : Module.finrank K (Col L → K) = n := by
    rw [Module.finrank_pi,col_card L h]
  rw [← hdim]
  apply WordFiltration.cutoff (action L x) _ (Commuting.act_cons L x)
  obtain ⟨b,hb⟩ := hx.2.2 rfl
  refine ⟨b,?_⟩
  intro j w hw
  funext c
  rw [← act_term L x hx]
  exact hb (run w,j) (by simpa [deg_run]) c

theorem extend_zero (x : Cell L → K)
    (hn : ∀ j w, List.length w = n → Commuting.act L x j w = 0) :
    ∀ j w, n ≤ w.length → Commuting.act L x j w = 0 := by
  intro j w
  induction w with
  | nil => exact fun h => hn j [] (by simp at h; simp [h])
  | cons i w ih =>
    intro h
    rcases h.eq_or_lt with eq | lt
    · exact hn _ _ eq.symm
    rw [Commuting.act_cons,ih (by simp at lt; omega)]
    exact Commuting.zero _ _ _

def composite (i j : Var m) (a c : Col L) : Form K (Cell L) :=
  addList (L.basis.map fun b => .mul (.x (.inr (i,a),b)) (.x (.inr (j,b),c)))

@[simp] theorem eval_composite (x : Cell L → K) (i j : Var m) (a c : Col L) :
    (composite L i j a c).atPt x = mulRow L x j (matrix L x i a) c := by
  rw [composite,eval_list]
  rfl

variable (K) in
def relations (n : ℕ) (p : Bool) : Set (MvPolynomial (Cell L) K) :=
  {f | (∃ i j a c, f = poly (composite L i j a c) - poly (composite L j i a c)) ∨
       (∃ a c : Col L, f = poly (evalTerm L a.val c) - C (delta L a c)) ∨
       (p = true ∧ ∃ j w c, List.length w = n ∧ f = poly (vec L j w c))}

variable (K) in
def defining (n : ℕ) (p : Bool) := Ideal.span (relations K L n p)

variable (K) in
abbrev Ring (n : ℕ) (p : Bool) := MvPolynomial (Cell L) K ⧸ defining K L n p

theorem zero_iff (h : Valid L n) (p : Bool) (x : Cell L → K) :
    equations L p x ↔ x ∈ zeroLocus K (defining K L n p) := by
  rw [defining, zeroLocus_span]
  constructor
  · intro hx f hf
    rcases hf with ⟨i,j,a,c,rfl⟩|⟨a,c,rfl⟩|⟨rfl,j,w,c,hw,rfl⟩
    · rw [map_sub,eval_poly,eval_poly,eval_composite,eval_composite,hx.1,sub_self]
    · rw [map_sub,eval_poly,aeval_C,hx.2.1]; exact sub_self _
    · rw [eval_poly]
      exact congrFun (vanishing L h x hx j w hw.ge) c
  · intro hx
    refine ⟨?_,?_,?_⟩
    · intro i j a c
      simpa only [map_sub,eval_poly,eval_composite,sub_eq_zero] using hx _ (Or.inl ⟨i,j,a,c,rfl⟩)
    · intro a c
      have H := hx _ (Or.inr (Or.inl ⟨a,c,rfl⟩))
      rw [map_sub,eval_poly,aeval_C,sub_eq_zero] at H
      exact H
    · intro hp
      have hn (j w) (hw : List.length w = n) : Commuting.act L x j w = 0 := by
        funext c
        exact (eval_poly x _).symm.trans (hx _ (Or.inr (Or.inr ⟨hp,j,w,c,hw,rfl⟩)))
      refine ⟨n,fun t ht c => ?_⟩
      have hw : n ≤ (word t.1).length := by
        rw [← deg_run, show run (word t.1) = t.1 from Classical.choose_spec (reached t.1)]
        exact ht.le
      exact congrFun (extend_zero L x hn t.2 _ hw) c

theorem ambient (h : Valid L n) (p : Bool) :
    ringKrullDim (Ring K L n p) ≤ ↑((e+(m+1)*n)*n) := by
  let _ := colType L h
  refine (ringKrullDim_quotient_le _).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    show ringKrullDim K = 0 from Order.krullDim_eq_zero_of_unique,zero_add,cell_card L h]

theorem geometric_iff [IsAlgClosed K] (h : Valid L n) (p : Bool) (d : ℕ) :
    chain (basic (equations (K := K) L p)) d ↔
      (d : WithBot ℕ∞) ≤ ringKrullDim (Ring K L n p) := by
  let _ := colType L h
  exact KrullChart.chain_iff (zero_iff L h p) d

theorem quotient_iff [IsAlgClosed K] (h : Valid L n) (p : Bool) (d : ℕ) :
    chain (Congruence.opens (K := K) L p) d ↔
      (d : WithBot ℕ∞) ≤ ringKrullDim (Ring K L n p) :=
  (Congruence.chains L p d h.unique h.all).trans
    ((Commuting.chain_iff L p d h.ordinary h.unique h.all).trans (geometric_iff L h p d))

end HilbertQuarter.ChartRing
