import GraphData
import LinearIndex

/-!
# Linear constraints for two commuting actions
-/
noncomputable section
namespace HilbertQuarter.Join
open Module Invariant Plucker
variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]

def bracket (X : End L V) (Y : End L W) : End L (V →ₗ[L] W) where
  toFun Z := Y.comp Z - Z.comp X
  map_add' Z Z' := by ext; simp; abel
  map_smul' t Z := by ext; simp [smul_sub]

theorem bracket_apply (X : End L V) (Y : End L W) (Z : V →ₗ[L] W) (a : V) :
    bracket X Y Z a = Y (Z a) - Z (X a) := rfl

def Fixed (X : End L V) (A : Submodule L V) := ∀ a ∈ A, X a ∈ A

def transports (A : Submodule L V) (B : Submodule L W) (X : End L V) (Y : End L W) :
    Submodule L (V →ₗ[L] W) where
  carrier := {Z | ∀ a ∈ A, bracket X Y Z a ∈ B}
  zero_mem' := by simp
  add_mem' := by
    intro Z Z' hz hz' a ha
    rw [map_add,LinearMap.add_apply]
    exact B.add_mem (hz a ha) (hz' a ha)
  smul_mem' := by
    intro t Z hz a ha
    rw [map_smul,LinearMap.smul_apply]
    exact B.smul_mem _ (hz a ha)

def intertwine (A : Submodule L V) (X : End L V) (Y : End L W) :=
  transports A ⊥ X Y

theorem intertwines {A : Submodule L V} {X : End L V} {Y : End L W} {Z : V →ₗ[L] W} :
    Z ∈ intertwine A X Y ↔ ∀ a ∈ A, Y (Z a) = Z (X a) := by
  change (∀ a ∈ A, Y (Z a) - Z (X a) ∈ (⊥ : Submodule L W)) ↔ _
  simp only [Submodule.mem_bot,sub_eq_zero]

def restrictTo (A : Submodule L V) : (V →ₗ[L] W) →ₗ[L] (A →ₗ[L] W) where
  toFun Z := Z.comp A.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inside (X : End L V) (A : Submodule L V) (h : Fixed X A) : End L A :=
  X.restrict fun _ => h _

def common (A : Submodule L V) (X U : End L V) (Y D : End L W) :=
  (intertwine A X Y ⊓ intertwine A U D).map (restrictTo A)

theorem bracket_preserves {X U : End L V} {Y D : End L W} (hu : Commute X U) (hd : Commute Y D)
    {A : Submodule L V} (hs : Fixed U A) {Z : V →ₗ[L] W} (hz : Z ∈ intertwine A X Y) :
    bracket U D Z ∈ intertwine A X Y := by
  rw [intertwines] at hz ⊢
  intro a ha
  rw [bracket_apply,bracket_apply,map_sub,
    show Y (D _) = D (Y (Z a)) from LinearMap.congr_fun hd.eq _,
    show U (X a) = X (U a) from LinearMap.congr_fun hu.symm.eq _,
    hz _ ha,hz _ (hs _ ha)]

variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X U : End L (I → L)} {Y D : End L (J → L)} {A : Submodule L (I → L)}
  {B : Submodule L (J → L)} {Z : Maps L I J}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Splits.transports {C : Submodule L (I ⊕ J → L)} (h : Splits C Z)
    (hs : Fixed (block X Y) C) : Z ∈ transports (proj C) (inter C) X Y := by
  intro a ha
  have hh := (h.test _).mp (hs _ (h _ ha))
  exact hh.2

omit [Fintype J] [DecidableEq J] in
theorem transport_entries (rx : Rational K X) (ry : Rational K Y)
    {E : IntermediateField K L} (ha : Defined E A) (hb : Defined E B)
    (hz : Z ∈ transports A B X Y) (f : L →ₗ[E] L) :
    onEntries f Z ∈ transports A B X Y := by
  apply ha.test (bracket X Y (onEntries f Z)) B
  intro a h hv
  have hh := hb f _ (hz _ h)
  rw [bracket_apply,entries_apply f Z hv,entries_apply f Z (rx.values hv),← ry E f]
  have he : f ∘ (bracket X Y Z a) = f ∘ Y (Z a) - f ∘ Z (X a) :=
    funext fun _ => map_sub f _ _
  rwa [← he]

end HilbertQuarter.Join
