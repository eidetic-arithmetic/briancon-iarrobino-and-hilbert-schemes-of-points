import SubspaceCost

/-!
# Bounds on invariant subspaces over all extension fields

The specialization test uses a generic parameter over the field of
coefficients. The bound is exactly on the independent parameters of a
subspace, so it can be applied after partial records have been fixed.
-/
noncomputable section
namespace HilbertQuarter
open Parameters Plucker Matrix
open scoped Polynomial
variable {K L F I U : Type} [Field K] [Field L] [Field F] [Algebra K L]
   [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem Parameters.fresh_base [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    (x : I → L) {z : F} (hz : Transcendental L z) :
    count K x = count (generated K (fun _ : Unit => z)) (algebraMap L F ∘ x) := by
  let v := fun _ : Unit => z
  let y := algebraMap L F ∘ x
  have e : count K (Sum.elim y v) = count K (Sum.elim v y) := by
    unfold count
    rw [Set.Sum.elim_range,Set.Sum.elim_range,Set.union_comm]
  rw [add_fresh K x hz,merge,one (hz.of_tower_top K),add_comm 1] at e
  exact Cardinal.add_one_le_add_one_iff.mp e.le |>.antisymm
    (Cardinal.add_one_le_add_one_iff.mp e.ge)

namespace Invariant

omit [Fintype I] [DecidableEq I] in
def extend (A : U → Matrix I I K) (L : Type) [Field L] [Algebra K L] (u : U) :=
  (A u).map (algebraMap K L)

/-- Uniform coordinate bound for every invariant subspace, with no
restriction on its dimension, over every extension field. -/
def Bound (A : U → Matrix I I K) (d : Cardinal) :=
  ∀ (L : Type) [Field L] [Algebra K L] (W : Submodule L (I → L)),
    Kept (extend A L) W → cost K W ≤ d

variable {A : U → Matrix I I K} {d c : Cardinal}

theorem Bound.mono (h : Bound A d) (hd : d ≤ c) : Bound A c :=
  fun L _ _ W hs => (h L W hs).trans hd

theorem Bound.at_base (h : Bound A d) (W : Submodule K (I → K)) (hw : Kept A W) :
    cost K W ≤ d := by
  have e : extend A K = A := rfl
  exact h K W (e.symm ▸ hw)

theorem Bound.change (h : Bound A d) (L : Type) [Field L] [Algebra K L] :
    Bound (extend A L) d := by
  intro F _ _ W hw
  let _ : Algebra K F := Algebra.compHom F (algebraMap K L)
  let _ : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq' rfl
  exact (restrict L (code W)).trans (h F W hw)

theorem Bound.generic (A : U → Matrix I I K[X]) (h : Bound (atParam A (0 : K)) d)
    (t : L) (ht : Transcendental K t) (W : Submodule L (I → L))
    (hw : Kept (atParam A t) W) :
    cost (generated K (fun _ : Unit => t)) W ≤ d := by
  have hs : Stable (atParam A t) (basis W) := by
    rw [stable_iff,space_basis]
    exact hw
  obtain ⟨F,_,_,q,Y,hq,hY,hc⟩ := specialize A t ht (pivot_basis W) hs
  refine hc.trans ?_
  rw [← cost_space K hq]
  have he : extend (atParam A (0 : K)) F = atParam A (0 : F) := by
    have he := at_map A (0 : K) (Algebra.ofId K F)
    rw [map_zero] at he
    exact he
  apply h
  rw [he]
  exact stable_iff.mp hY

theorem fresh_lift [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    {z : F} (hz : Transcendental L z) (W : Submodule L (I → L)) (hw : Kept (extend A L) W) :
    ∃ V : Submodule F (I → F), Kept (extend A F) V ∧
      Module.finrank L W = Module.finrank F V ∧
      cost K W = cost (generated K (fun _ : Unit => z)) V := by
  let Y := (basis W).map (algebraMap L F)
  have hp : rows Subtype.val Y = 1 := by
    unfold Y
    rw [← rows_map,pivot_basis,Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨space Y,?_,?_,?_⟩
  · have hs : Stable (extend A L) (basis W) := by
      rw [stable_iff,space_basis]
      exact hw
    have e : extend A F = (fun u => (extend A L u).map (algebraMap L F)) := by
      funext u
      ext i j
      exact IsScalarTower.algebraMap_apply K L F _
    rw [e]
    exact stable_iff.mp (stable_map hs (algebraMap L F))
  · have h := dim (pivot_basis W)
    rw [space_basis] at h
    exact h.trans (dim hp).symm
  · rw [cost_space _ hp]
    exact fresh_base (code W) hz

end Invariant
end HilbertQuarter
