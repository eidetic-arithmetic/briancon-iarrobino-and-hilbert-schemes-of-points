import BorelBox

/-!
# Removing the cardinality restriction for Borel selection

Extension by one independent variable preserves the whole sequence of
jet ranks and the relative transcendence degree. The new ground field
is infinite even in positive characteristic.
-/
noncomputable section
namespace HilbertQuarter
open Parameters Echelon Plucker Matrix Module

theorem Parameters.infinite_generated (K : Type) [Field K] {L : Type} [Field L]
    [Algebra K L] {t : L} (ht : Transcendental K t) :
    Infinite (generated K (fun _ : Unit => t)) := by
  let E := generated K (fun _ : Unit => t)
  let x : E := ⟨t,Parameters.mem K _ ()⟩
  have H : Transcendental K x :=
    (transcendental_algebraMap_iff (algebraMap E L).injective).mp ht
  exact H.infinite

namespace Box
variable {U K L F J : Type} [Fintype U] [DecidableEq U] [Field K] [Field L] [Field F]
  [Algebra K L] [Fintype J] [DecidableEq J] {n e r : ℕ}

omit [Fintype U] [DecidableEq U] [Fintype J] in
theorem map_order {a : Idx U e n → ℕ} {p : J → Idx U e n} {X : Matrix (Idx U e n) J L}
    (h : Ordered a p X) (f : L →+* F) : Ordered a p (X.map f) := by
  constructor
  · rw [← rows_map,h.pivot,Matrix.map_one _ (map_zero _) (map_one _)]
  · intro i j ne
    exact h.later _ _ (fun he => ne (by simp [he]))

theorem lift_jets (K : Type) [Field K] [Algebra K L] [Algebra K F] [Algebra L F]
    [IsScalarTower K L F] {t : F} (ht : Transcendental L t) (u : U ≃ Fin r)
    (W : Submodule L (Idx U e n → L)) (hw : Kept (nil L U e n) W) :
    ∃ Y : Submodule F (Idx U e n → F), Kept (nil F U e n) Y ∧
      finrank L W = finrank F Y ∧ (∀ d, jetRank W d = jetRank Y d) ∧
      cost K W = cost (generated K (fun _ : Unit => t)) Y := by
  let a : Idx U e n → ℕ := weight (priority e n u) Fin.val
  obtain ⟨s,p,X,h⟩ := Echelon.choose (P := fun Y => Y = W) a ⟨W,rfl⟩
  let f := algebraMap L F
  have hy := map_order h.ordered f
  have ha (b c : Idx U e n) (hbc : degree b < degree c) : a b < a c := degree_lt_weight u hbc
  have he : space X = W := h.chosen
  rw [← he] at hw ⊢
  refine ⟨space (X.map f),?_,(dim h.pivot).trans (dim hy.pivot).symm,?_,?_⟩
  · have hs := stable_map (stable_iff.mpr hw) f
    change Stable (Invariant.extend (nil L U e n) F) _ at hs
    rw [nil_extend] at hs
    exact stable_iff.mp hs
  · exact fun d => (jet_eq h.ordered ha d).trans (jet_eq hy ha d).symm
  · rw [cost_space _ h.pivot,cost_space _ hy.pivot]
    exact fresh_base (entries X) ht

open Monomial ChartRing
attribute [local instance] varType
open scoped Classical

def order (m : ℕ) : Var m ≃ Fin (m+1) := Fintype.equivFinOfCardEq (var_card m)

variable {m : ℕ} [NeZero n]

theorem any_field (K : Type) [Field K] [Algebra K L] (he : 0 < e)
    (W : Submodule L (Idx (Var m) e n → L)) (hw : Kept (nil L (Var m) e n) W)
    (hd : n + finrank L W = Fintype.card (Idx (Var m) e n)) :
    ∃ (E : Type) (_ : Field E) (_ : Infinite E) (_ : Algebra K E)
      (O : Finset (Idx (Var m) e n)), Down O ∧ Borel E (order m) O ∧ O.card = n ∧
      (∀ d, jetRank W d = (early O d).card) ∧
      ∀ (D : ℕ) [NeZero D] (b : Cardinal),
        Invariant.Bound (Band.cut (band O (grid D O)) (nil E (Var m) e n)) b →
        cost K W ≤ ↑(bill D O) + b := by
  let t := fresh L
  let E := generated K (fun _ : Unit => t)
  let _ : Infinite E := infinite_generated K ((trans L).of_tower_top K)
  obtain ⟨Y,hY,hr,hj,hc⟩ := lift_jets K (trans L) (order m) W hw
  rw [hr] at hd
  obtain ⟨O,hO,hb,ho,hj',hp⟩ := reduce E (order m) he Y hY (contains_tail Y hY hd) hd
  exact ⟨E,inferInstance,inferInstance,inferInstance,O,hO,hb,ho,
    fun d => (hj d).trans (hj' d),hc.symm ▸ hp⟩

end Box
end HilbertQuarter
