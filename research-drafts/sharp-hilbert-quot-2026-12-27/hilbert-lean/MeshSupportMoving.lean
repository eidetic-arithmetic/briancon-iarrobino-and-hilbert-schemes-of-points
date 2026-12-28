import MeshSupportReconstruct
import AllFields
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Moving-support bounds with the recorded local lengths

Passing to an algebraic closure preserves the chart's parameter count.
Each support contributes its coordinates and its normalized punctual
chart. In particular, the affine support cost is at most r times the
number of distinct supports.
-/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Module ChartPoints MatrixChart Monomial Jets ChartRing Parameters
attribute [local instance] varType

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {m e n : ℕ} {L : Frame m e} [Finite (Col L)] {x : Cell L → F}

theorem normal_map {G : Type} [Field G] [Algebra K G] (f : F →ₐ[K] G)
    (hL : Valid L n) {b : Bool} (hx : Normal L n b (ops L x) (generators L x)) :
    Normal L n b (ops L (f ∘ x)) (generators L (f ∘ x)) := by
  let a := (points K F L hL b).symm ⟨x,hx⟩
  have he : (points K F L hL b a).val = x :=
    congrArg Subtype.val ((points K F L hL b).apply_symm_apply ⟨x,hx⟩)
  have hg : (points K G L hL b (f.comp a)).val = f ∘ x := by
    funext i
    change f ((points K F L hL b a).val i) = f (x i)
    rw [he]
  rw [← hg]
  exact (points K G L hL b (f.comp a)).property

/-- Read an arbitrary field-valued chart over a geometric extension
without changing its parameter count over the original base. -/
theorem algebraic_closure_chart_map (hL : Valid L n) {b : Bool}
    (hx : Normal L n b (ops L x) (generators L x)) :
    ∃ (G : Type) (_ : Field G) (_ : IsAlgClosed G) (_ : Algebra K G)
      (_ : Algebra F G) (_ : IsScalarTower K F G) (_ : Algebra.IsAlgebraic F G)
      (z : Cell L → G),
      z = algebraMap F G ∘ x ∧
      Normal L n b (ops L z) (generators L z) ∧ count K z = count K x := by
  let G := AlgebraicClosure F
  let f := IsScalarTower.toAlgHom K F G
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f ∘ x, rfl, normal_map f hL hx, Parameters.map K f x⟩

theorem algebraic_closure_chart (hL : Valid L n) {b : Bool}
    (hx : Normal L n b (ops L x) (generators L x)) :
    ∃ (G : Type) (_ : Field G) (_ : IsAlgClosed G) (_ : Algebra K G)
      (z : Cell L → G),
      Normal L n b (ops L z) (generators L z) ∧ count K z = count K x := by
  obtain ⟨G,_,_,_,_,_,_,z,_,hz,hc⟩ := algebraic_closure_chart_map (K := K) hL hx
  exact ⟨G,inferInstance,inferInstance,inferInstance,z,hz,hc⟩

variable [IsAlgClosed F]

theorem chart_support_overhead_equiv (hL : Valid L n)
    (hx : Normal L n false (ops L x) (generators L x)) :
    let T := ops L x
    let _ := pointType T hx.1
    ∃ (Q : Point T → Frame m e) (hQ : ∀ j, Valid (Q j) (finrank F (block T j)))
      (y : (j : Point T) → Cell (Q j) → F),
      (∀ j, let _ := colType (Q j) (hQ j)
        Normal (Q j) (finrank F (block T j)) true (ops (Q j) (y j)) (generators (Q j) (y j))) ∧
      (∀ j, let _ := colType (Q j) (hQ j)
        ∃ g : block T j ≃ₗ[F] Space (Q j) F,
        (∀ i a, g (restrictBlock T hx.1 j i a) = ops (Q j) (y j) i (g a) + j.val i • g a) ∧
        ∀ k, g (projected T (generators L x) hx.1 j k) = generators (Q j) (y j) k) ∧
      (∑ j : Point T, finrank F (block T j)) = n ∧
        count K x ≤ ↑((m+1) * Fintype.card (Point T)) + ∑ j, count K (y j) := by
  let T := ops L x
  let : Fintype (Point T) := pointType T hx.1
  let c : Point T × Var m → F := fun z => z.1.val z.2
  let E := generated K c
  let _ := colType L hL
  obtain ⟨Q,hQ,y,hn,hg,hcost⟩ := chart_support_cost_equiv (K := K) x hx
  have hd : finrank F (Space L F) = n :=
    (finrank_pi (R := F) (ι := Col L)).trans (col_card L hL)
  refine ⟨Q,hQ,y,hn,hg,(lengths_sum T hx.1).trans hd,?_⟩
  have hc : count K c ≤ ↑((m+1) * Fintype.card (Point T)) := by
    simpa [Cardinal.mk_fintype, Fintype.card_prod, var_card, Nat.mul_comm] using Parameters.bound K c
  have hy : (∑ j, count E (y j)) ≤ ∑ j, count K (y j) :=
    Finset.sum_le_sum fun j _ => Parameters.restrict E (y j)
  exact hcost.trans (add_le_add hc hy)

theorem chart_support_overhead (hL : Valid L n)
    (hx : Normal L n false (ops L x) (generators L x)) :
    let T := ops L x
    let _ := pointType T hx.1
    ∃ (Q : Point T → Frame m e) (hQ : ∀ j, Valid (Q j) (finrank F (block T j)))
      (y : (j : Point T) → Cell (Q j) → F),
      (∀ j, let _ := colType (Q j) (hQ j)
        Normal (Q j) (finrank F (block T j)) true (ops (Q j) (y j)) (generators (Q j) (y j))) ∧
      (∑ j : Point T, finrank F (block T j)) = n ∧
        count K x ≤ ↑((m+1) * Fintype.card (Point T)) + ∑ j, count K (y j) := by
  obtain ⟨Q,hQ,y,hy,_,hvol,hc⟩ := chart_support_overhead_equiv (K := K) hL hx
  exact ⟨Q,hQ,y,hy,hvol,hc⟩

end HilbertQuarter.MeshSupport
