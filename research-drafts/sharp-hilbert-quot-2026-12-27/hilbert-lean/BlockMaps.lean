import Plane
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Diagonal sums of actions and additivity of target bounds
-/
noncomputable section
namespace HilbertQuarter.Join
open Module Invariant
variable {F K I J V : Type} [Field F] [Field K] [Algebra K F] [AddCommGroup V] [Module F V]
  {X U : End F (I → F)} {Y D : End F (J → F)}

theorem block_pow (X : End F (I → F)) (Y : End F (J → F)) (k : ℕ) :
    block X Y ^ k = block (X^k) (Y^k) := by
  induction k with
  | zero =>
    apply LinearMap.ext
    intro v
    exact Join.ext (by simp) (by simp)
  | succ k ih =>
    apply LinearMap.ext
    intro w
    rw [pow_succ',ih,pow_succ' X,pow_succ' Y,mul_apply_eq_comp]
    exact Join.ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp])

theorem block_zero : block (0 : End F (I → F)) (0 : End F (J → F)) = 0 :=
  LinearMap.ext fun _ => Join.ext (by simp) (by simp)

theorem block_comm (hx : Commute X U) (hy : Commute Y D) :
    Commute (block X Y) (block U D) := by
  apply LinearMap.ext
  intro w
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  exact Join.ext (LinearMap.congr_fun hx.eq (left w)) (LinearMap.congr_fun hy.eq (right w))

theorem block_rat (hx : Rational K X) (hy : Rational K Y) : Rational K (block X Y) := by
  intro E f w
  exact Join.ext (hx E f (left w)) (hy E f (right w))

theorem rat_zero (K : Type) [Field K] [Algebra K F] :
    Rational K (0 : End F (I → F)) := by
  intro E f w
  ext
  simp

variable {A : Submodule F V} {S T : End F V}

theorem common_blocks [Finite I] [Finite J] [Module.Finite F V]
    (A : Submodule F V) (S T : End F V)
    (X U : End F (I → F)) (Y D : End F (J → F)) :
    finrank F (common A S T (block X Y) (block U D)) ≤
      finrank F (common A S T X U) + finrank F (common A S T Y D) := by
  let H := common A S T (block X Y) (block U D)
  have hl (Z : H) : left.comp Z.val ∈ common A S T X U := by
    obtain ⟨Z,⟨g,⟨hx,hu⟩,rfl⟩⟩ := Z
    refine ⟨left.comp g,⟨intertwines.mpr ?_,intertwines.mpr ?_⟩,rfl⟩
    · exact fun a ha => congrArg left (intertwines.mp hx a ha)
    · exact fun a ha => congrArg left (intertwines.mp hu a ha)
  have hr (Z : H) : right.comp Z.val ∈ common A S T Y D := by
    obtain ⟨Z,⟨g,⟨hx,hu⟩,rfl⟩⟩ := Z
    refine ⟨right.comp g,⟨intertwines.mpr ?_,intertwines.mpr ?_⟩,rfl⟩
    · exact fun a ha => congrArg right (intertwines.mp hx a ha)
    · exact fun a ha => congrArg right (intertwines.mp hu a ha)
  let P : H →ₗ[F] ↥(common A S T X U) × ↥(common A S T Y D) :=
    { toFun := fun Z => (⟨_,hl Z⟩,⟨_,hr Z⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp : Function.Injective P := by
    intro g f he
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact Join.ext (congrArg (fun z => z.1.val v) he) (congrArg (fun z => z.2.val v) he)
  let _ : Module.Finite F (common A S T X U) := inferInstance
  let _ : Module.Finite F (common A S T Y D) := inferInstance
  let _ : Module.Free F (common A S T X U) := Module.Free.of_divisionRing F ↥(common A S T X U)
  let _ : Module.Free F (common A S T Y D) := Module.Free.of_divisionRing F ↥(common A S T Y D)
  exact (LinearMap.finrank_le_finrank_of_injective hp).trans_eq finrank_prod

theorem ker_block [Fintype I] [Fintype J] (X : End F (I → F)) (Y : End F (J → F)) :
    finrank F (LinearMap.ker (block X Y)) =
      finrank F (LinearMap.ker X) + finrank F (LinearMap.ker Y) := by
  have h₁ : proj (LinearMap.ker (block X Y)) = LinearMap.ker X := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (congrArg left (show block X Y v = 0 from hv)).trans (map_zero left)
    · intro hx
      exact ⟨pair x 0,Join.ext (by rw [left_block,left_pair,hx,map_zero])
        (by simp),rfl⟩
  have h₂ : inter (LinearMap.ker (block X Y)) = LinearMap.ker Y := by
    ext y
    constructor
    · intro hy
      exact (congrArg right (show block X Y (vertical y) = 0 from hy)).trans (map_zero right)
    · intro hy
      change block X Y (vertical y) = 0
      rw [block_vert,show Y y = 0 from hy,map_zero]
  rw [← h₁,← h₂,dims]

end HilbertQuarter.Join
