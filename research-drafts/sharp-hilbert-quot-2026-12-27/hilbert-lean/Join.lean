import FlagCost

/-!
# Projection, intersection and graphs in two coordinate blocks
-/
noncomputable section
namespace HilbertQuarter.Join
open Module
variable {I J F : Type} [Field F]

abbrev pair (a : I → F) (b : J → F) : I ⊕ J → F := Sum.elim a b

def left : (I ⊕ J → F) →ₗ[F] (I → F) := LinearMap.funLeft F F Sum.inl
def right : (I ⊕ J → F) →ₗ[F] (J → F) := LinearMap.funLeft F F Sum.inr

def vertical : (J → F) →ₗ[F] (I ⊕ J → F) where
  toFun b := pair 0 b
  map_add' b b' := by ext (i | j) <;> simp [pair]
  map_smul' t b := by ext (i | j) <;> simp [pair]

def graph (Z : (I → F) →ₗ[F] (J → F)) : (I → F) →ₗ[F] (I ⊕ J → F) where
  toFun a := pair a (Z a)
  map_add' a b := by ext (i | j) <;> simp [pair]
  map_smul' t a := by ext (i | j) <;> simp [pair]

def block (X : Module.End F (I → F)) (Y : Module.End F (J → F)) : Module.End F (I ⊕ J → F) where
  toFun v := pair (X (left v)) (Y (right v))
  map_add' a b := by ext (i | j) <;> simp [pair]
  map_smul' t a := by ext (i | j) <;> simp [pair]

@[simp] theorem left_pair (a : I → F) (b : J → F) : left (pair a b) = a := rfl
@[simp] theorem right_pair (a : I → F) (b : J → F) : right (pair a b) = b := rfl
@[simp] theorem both (v : I ⊕ J → F) : pair (left v) (right v) = v := by ext (i|j) <;> rfl
@[simp] theorem left_vert (b : J → F) : left (vertical (I := I) b) = 0 := rfl
@[simp] theorem right_vert (b : J → F) : right (vertical (I := I) b) = b := rfl

@[simp] theorem left_graph (Z : (I → F) →ₗ[F] (J → F)) (v) : left (graph Z v) = v := rfl
@[simp] theorem right_graph (Z : (I → F) →ₗ[F] (J → F)) (v) : right (graph Z v) = Z v := rfl
@[simp] theorem left_block (X : Module.End F (I → F)) (Y : Module.End F (J → F)) (v) :
    left (block X Y v) = X (left v) := rfl
@[simp] theorem right_block (X : Module.End F (I → F)) (Y : Module.End F (J → F)) (v) :
    right (block X Y v) = Y (right v) := rfl
@[simp] theorem block_vert (X : Module.End F (I → F)) (Y : Module.End F (J → F)) (v) :
    block X Y (vertical v) = vertical (Y v) := by
  change pair (X 0) (Y v) = pair 0 _
  rw [map_zero]

theorem ext {v w : I ⊕ J → F} (h : left v = left w) (g : right v = right w) : v = w :=
  (both v).symm.trans (by rw [h,g,both])

theorem vert_iff {v : I ⊕ J → F} (h : left v = 0) : vertical (right v) = v :=
  ext h.symm rfl

def proj (C : Submodule F (I ⊕ J → F)) := C.map left
def inter (C : Submodule F (I ⊕ J → F)) := C.comap vertical

def Splits (C : Submodule F (I ⊕ J → F)) (Z : (I → F) →ₗ[F] (J → F)) :=
  ∀ a ∈ proj C, graph Z a ∈ C

variable {C D : Submodule F (I ⊕ J → F)} {Z : (I → F) →ₗ[F] (J → F)}

theorem projects {v} (hv : v ∈ C) : left v ∈ proj C := ⟨_,hv,rfl⟩
theorem proj_mono (h : C ≤ D) : proj C ≤ proj D := Submodule.map_mono h
theorem inter_mono (h : C ≤ D) : inter C ≤ inter D := Submodule.comap_mono h

theorem Splits.test (h : Splits C Z) (v : I ⊕ J → F) :
    v ∈ C ↔ left v ∈ proj C ∧ right v - Z (left v) ∈ inter C := by
  have he : vertical (right v - Z (left v)) = v - graph Z (left v) :=
    ext (by simp) (by simp)
  change v ∈ C ↔ left v ∈ proj C ∧ vertical (right v - Z (left v)) ∈ C
  rw [he]
  exact ⟨fun hv => ⟨projects hv,C.sub_mem hv (h _ (projects hv))⟩,
    fun ⟨ha,hb⟩ => (C.sub_mem_iff_left (h _ ha)).mp hb⟩

theorem dims [Fintype I] [Fintype J] (C : Submodule F (I ⊕ J → F)) :
    finrank F (proj C) + finrank F (inter C) = finrank F C := by
  let f := left.comp C.subtype
  have he : LinearMap.range f = proj C := by rw [LinearMap.range_comp,C.range_subtype]; rfl
  have hi : LinearMap.range ((right.comp C.subtype).comp (LinearMap.ker f).subtype) = inter C := by
    ext b
    constructor
    · rintro ⟨v,rfl⟩
      change vertical (right v.val.val) ∈ C
      rw [vert_iff (show left v.val.val = 0 from v.property)]
      exact v.val.property
    · intro hb
      exact ⟨⟨⟨vertical b,hb⟩,rfl⟩,rfl⟩
  have hj : Function.Injective ((right.comp C.subtype).comp (LinearMap.ker f).subtype) := by
    intro v w hv
    exact Subtype.ext (Subtype.ext (ext
      ((show left v.val.val = 0 from v.property).trans
      (show left w.val.val = 0 from w.property).symm) hv))
  rw [← he,← hi,LinearMap.finrank_range_of_inj hj,LinearMap.finrank_range_add_finrank_ker]

end HilbertQuarter.Join
