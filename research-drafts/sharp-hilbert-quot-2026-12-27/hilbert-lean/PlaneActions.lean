import BlockMaps

/-!
# Actions and padding on one plane
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join Invariant
variable {K F : Type} [Field K] [Field F] [Algebra K F] {P : List (Ray K)} {h : ℕ}

theorem plane_comm (F : Type) [Field F] [Algebra K F] (P : List (Ray K)) :
    Commute (primaryAction F P) (secondary F P) := by
  induction P with
  | nil => exact Commute.refl _
  | cons i P ih => exact block_comm (i.commute F) ih

theorem plane_rat (F : Type) [Field F] [Algebra K F] (P : List (Ray K)) :
    Rational K (primaryAction F P) ∧ Rational K (secondary F P) := by
  induction P with
  | nil => exact ⟨rat_zero K,rat_zero K⟩
  | cons i P ih => exact ⟨block_rat (i.x_rat F) ih.1,block_rat (i.u_rat F) ih.2⟩

theorem plane_end (F : Type) [Field F] [Algebra K F] {m : ℕ} (hm : ∀ i ∈ P, i.m ≤ m) :
    primaryAction F P ^ m = 0 := by
  induction P with
  | nil =>
    change (0 : End F (Empty → F))^m = 0
    exact Subsingleton.elim _ _
  | cons i P ih =>
    change block (i.x F) (primaryAction F P) ^ m = 0
    rw [block_pow,i.ends F (hm _ List.mem_cons_self),
      ih (fun j hj => hm _ (List.mem_cons_of_mem _ hj)),block_zero]

theorem Ray.padded (i : Ray K) (F : Type) [Field F] [Algebra K F] {h : ℕ}
    (hm : h+1 ≤ i.m) : LinearMap.ker (i.x F) ≤ LinearMap.range (i.x F ^ h) := by
  rw [Ray.x,ker_scaled (i.nonzero F),power_range (i.nonzero F)]
  apply tail_mono
  have he := Nat.mul_le_mul_right i.a hm
  rw [Nat.add_mul,one_mul] at he
  unfold Ray.len
  omega

theorem plane_padded (F : Type) [Field F] [Algebra K F] (hp : Ready h P) :
    LinearMap.ker (primaryAction F P) ≤ LinearMap.range (primaryAction F P ^ h) := by
  induction P with
  | nil =>
    intro v _
    exact ⟨0,show ((0 : End F (Empty → F))^h) 0 = v from Subsingleton.elim _ _⟩
  | cons i P ih =>
    obtain ⟨hi,_,ht⟩ := ready_cons.mp hp
    change LinearMap.ker (block (i.x F) (primaryAction F P)) ≤
      LinearMap.range (block (i.x F) (primaryAction F P) ^ h)
    rw [block_pow]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hx : i.x F (left v) = 0 := (congrArg left hv).trans (map_zero _)
    have hy : primaryAction F P (right v) = 0 := (congrArg right hv).trans (map_zero _)
    obtain ⟨x,hx'⟩ := i.padded F hi hx
    obtain ⟨y,hy'⟩ := ih ht hy
    exact ⟨pair x y,Join.ext hx' hy'⟩

theorem plane_width (F : Type) [Field F] [Algebra K F] (hp : Ready h P) :
    finrank F (LinearMap.ker (primaryAction F P)) = widthSum P := by
  induction P with
  | nil =>
    change finrank F (LinearMap.ker (0 : End F (Empty → F))) = 0
    exact finrank_zero_of_subsingleton
  | cons i P ih =>
    obtain ⟨hi,_,ht⟩ := ready_cons.mp hp
    change finrank F (LinearMap.ker (block (i.x F) (primaryAction F P))) = _
    rw [ker_block,ih ht,Ray.x,ker_scaled (i.nonzero F),
      tail_rank (show i.a ≤ i.len from Nat.le_mul_of_pos_left i.a (by omega))]
    simp [widthSum]

theorem all_cross (i : Ray K) (hp : ∀ j ∈ P, i.Before j h)
    {A : Submodule F (Str F i.len)} (hx : Fixed (i.x F) A) (hu : Fixed (i.u F) A)
    (hh : ∀ v, (i.x F ^ h) v ∈ A) :
    finrank F (common A (i.x F) (i.u F) (primaryAction F P) (secondary F P)) ≤ across i P := by
  induction P with
  | nil =>
    change finrank F (common A (i.x F) (i.u F)
      (0 : End F (Empty → F)) (0 : End F (Empty → F))) ≤ 0
    exact finrank_zero_of_subsingleton.le
  | cons j P ih =>
    apply (common_blocks A (i.x F) (i.u F) (j.x F) (j.u F) (primaryAction F P) (secondary F P)).trans
    rw [across,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (i.cross_dim (hp _ List.mem_cons_self) hx hu hh)
      (ih (fun k hk => hp k (List.mem_cons_of_mem _ hk)))

end HilbertQuarter.Branch
