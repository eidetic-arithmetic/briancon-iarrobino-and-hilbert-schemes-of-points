import InvariantBound

/-!
# Passing a dimension bound to a subquotient

Lift a subspace W as the sum of its chosen lifts with the kernel Z.
Pulling back by the lift recovers W. Only the lift has to be defined
over the counting field. The kernel need not be defined there.
-/
noncomputable section
namespace HilbertQuarter.Invariant
open Parameters Plucker Matrix
open scoped Polynomial

variable {K L I J U V : Type} [Field K] [Field L] [Algebra K L]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def Dominates (K : Type) [Field K] [Algebra K L] (A : U → Matrix I I L)
    (B : V → Matrix J J L) :=
  ∀ W, Kept A W → ∃ Y, Kept B Y ∧ cost K W ≤ cost K Y

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
def Rational (K : Type) [Field K] [Algebra K L] (T : (I → L) →ₗ[L] (J → L)) :=
  ∀ (E : IntermediateField K L) (f : L →ₗ[E] L) v, f ∘ T v = T (f ∘ v)

variable {A : U → Matrix I I L} {B : V → Matrix J J L}

theorem subquotient (T : (I → L) →ₗ[L] (J → L)) (hT : Rational K T)
    (Z : Submodule L (J → L)) (hZ : Kept B Z) (inj : ∀ v, T v ∈ Z → v = 0)
    (h : ∀ W, Kept A W → ∀ u v, v ∈ W → B u *ᵥ T v ∈ W.map T ⊔ Z) :
    Dominates K A B := by
  intro W hw
  let Y := W.map T ⊔ Z
  have hy : Kept B Y := by
    intro u z hz
    obtain ⟨a,⟨v,hv,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mulVec_add]
    exact Y.add_mem (h W hw u v hv) ((show Z ≤ Y from le_sup_right) (hZ u b hb))
  have eq : Y.comap T = W := by
    apply le_antisymm
    · intro v hv
      obtain ⟨a,⟨w,hw,rfl⟩,z,hz,e⟩ := Submodule.mem_sup.mp (show T v ∈ Y from hv)
      have he : T (v - w) = z := by rw [map_sub,← e,add_sub_cancel_left]
      rwa [sub_eq_zero.mp (inj (v-w) (he.symm ▸ hz))]
    · intro v hv
      exact (show W.map T ≤ Y from le_sup_left) (show T v ∈ W.map T from ⟨v,hv,rfl⟩)
  refine ⟨Y,hy,rational_cost ?_⟩
  rw [← eq]
  exact (over K Y).comap T (hT _)

theorem embedding (T : (I → L) →ₗ[L] (J → L)) (hT : Rational K T)
    (hi : Function.Injective T)
    (h : ∀ W, Kept A W → ∀ u v, v ∈ W → B u *ᵥ T v ∈ W.map T) :
    Dominates K A B := by
  apply subquotient T hT ⊥
  · intro u v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv,mulVec_zero]
  · intro v hv
    exact hi (by rw [map_zero]; exact hv)
  · simpa using h

theorem Bound.family {A : U → Matrix I I K} (P : V → Matrix J J K[X]) {d : Cardinal}
    (hb : Bound (atParam P (0 : K)) d)
    (h : ∀ (F : Type) [Field F] [Algebra K F] (t : F), Transcendental K t →
      Dominates (generated K (fun _ : Unit => t)) (extend A F) (atParam P t)) :
    Bound A d := by
  intro E _ _ W hw
  let F := Extension E
  let t := fresh E
  have ht : Transcendental K t := (trans E).of_tower_top K
  obtain ⟨Y,hY,_,he⟩ := fresh_lift (K := K) (trans E) W hw
  obtain ⟨Z,hZ,hc⟩ := h F t ht Y hY
  rw [he]
  exact hc.trans (hb.generic P t ht Z hZ)

end HilbertQuarter.Invariant
