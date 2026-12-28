import WeightLimit

/-!
# A filtered limit with the exact dimension of the subspace

Here the ground field can contain preliminary records. We preserve the
dimension of each subspace, in addition to bounding its parameter count.
-/
noncomputable section
namespace HilbertQuarter.Invariant
open Plucker Parameters Matrix Module
open scoped Polynomial
variable {K L I J U : Type} [Field K] [Field L] [Algebra K L]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem cost_map (T : (I → L) →ₗ[L] (J → L)) (h : Rational K T)
    (hi : Function.Injective T) (W : Submodule L (I → L)) :
    cost K (W.map T) = cost K W := by
  apply le_antisymm
  · exact rational_cost ((over K W).map T (h _))
  · have hc := (over K (W.map T)).comap T (h _)
    rw [Submodule.comap_map_eq_of_injective hi] at hc
    exact rational_cost hc

theorem generic_point (P : U → Matrix I I K[X]) (t : L) (ht : Transcendental K t)
    (Y : Submodule L (I → L)) (hY : Kept (atParam P t) Y) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (Z : Submodule F (I → F)),
      Kept (extend (atParam P (0 : K)) F) Z ∧
      finrank L Y = finrank F Z ∧ cost (generated K (fun _ : Unit => t)) Y ≤ cost K Z := by
  have hs : Stable (atParam P t) (basis Y) := by
    rw [stable_iff,space_basis]
    exact hY
  obtain ⟨F,_,_,q,X,hq,hX,hc⟩ := specialize P t ht (pivot_basis Y) hs
  refine ⟨F,inferInstance,inferInstance,space X,?_,?_,?_⟩
  · have he := at_map P (0 : K) (Algebra.ofId K F)
    rw [map_zero] at he
    rw [show extend (atParam P (0 : K)) F = atParam P (0 : F) from he]
    exact stable_iff.mp hX
  · have h := dim (pivot_basis Y)
    rw [space_basis] at h
    exact h.trans (dim hq).symm
  · rw [cost_space _ hq]
    exact hc

theorem filtered_point {A : U → Matrix I I K} {a : I → ℕ} {b c : U → ℕ}
    (h : Filtered A a b c) (W : Submodule L (I → L)) (hw : Kept (extend A L) W) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (Z : Submodule F (I → F)),
      Kept (extend (initial A a b c) F) Z ∧
      finrank L W = finrank F Z ∧ cost K W ≤ cost K Z := by
  let E := Extension L
  let t := fresh L
  have ht : Transcendental K t := (trans L).of_tower_top K
  obtain ⟨Y,hY,he,hc⟩ := fresh_lift (K := K) (trans L) W hw
  let D := diagonal a t
  have hd : Function.Injective D := diagonal_inj a ht.ne_zero
  have hs : Kept (atParam (family A a b c) t) (Y.map D) := by
    rintro u _ ⟨v,hv,rfl⟩
    apply (Submodule.smul_mem_iff _ (pow_ne_zero (b u) ht.ne_zero)).mp
    rw [show D = diagonal a t from rfl,intertwine h]
    exact (Y.map D).smul_mem _ ⟨_,hY u v hv,rfl⟩
  obtain ⟨F,_,_,Z,hZ,he',hc'⟩ := generic_point (family A a b c) t ht (Y.map D) hs
  rw [at_zero h] at hZ
  refine ⟨F,inferInstance,inferInstance,Z,hZ,?_,?_⟩
  · exact he.trans ((Submodule.equivMapOfInjective D hd Y).finrank_eq.trans he')
  · rw [hc]
    exact (cost_map D (diagonal_rat K a t) hd Y).symm.le.trans hc'

end HilbertQuarter.Invariant
