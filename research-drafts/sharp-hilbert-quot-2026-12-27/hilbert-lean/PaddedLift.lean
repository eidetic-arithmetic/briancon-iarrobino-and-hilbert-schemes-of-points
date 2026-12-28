import Sections

/-!
# Straightening a section on sufficiently long strings

Write X,Y for the two shifts. Assume Y^m = 0 and ker X lies in X^m A.
Starting from a linear map on A, m corrections using a right inverse to
X on XA give a map commuting with the shifts. All corrections belong
to the prescribed subspace when the initial error does.
-/
noncomputable section
namespace HilbertQuarter.Join
open Module
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {A : Submodule F V} {B : Submodule F W}
  {X : End F V} {Y : End F W} {m k : ℕ}

theorem Fixed.power (h : Fixed X A) (k : ℕ) : Fixed (X^k) A := by
  intro a ha
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ',mul_apply_eq_comp]; exact h _ ih

theorem Fixed.deeper (h : Fixed X A) (hk : k ≤ m) : A.map (X^m) ≤ A.map (X^k) := by
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨_,h.power (m-k) a ha,?_⟩
  rw [← mul_apply_eq_comp,← pow_add,Nat.add_sub_of_le hk]

def correct (X p : End F V) (Y : End F W) (Z : V →ₗ[F] W) : ℕ → V →ₗ[F] W
  | 0 => Z
  | k+1 => Z.comp (LinearMap.id - X.comp p) + Y.comp ((correct X p Y Z k).comp p)

theorem next (X p : End F V) (Y : End F W) (Z : V →ₗ[F] W) (k : ℕ) (a : V) :
    correct X p Y Z (k+1) a = Z (a - X (p a)) + Y (correct X p Y Z k (p a)) := rfl

variable {p : End F V} (Z : V →ₗ[F] W)

theorem stationary (X p : End F V) (Y : End F W) (hn : Y^m = 0) :
    correct X p Y Z (m+1) = correct X p Y Z m := by
  have aux (k : ℕ) (v : V) :
      correct X p Y Z (k+1) v - correct X p Y Z k v ∈ LinearMap.range (Y^k) := by
    induction k generalizing v with
    | zero => exact ⟨_,by rw [pow_zero,one_apply_eq_self]⟩
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih (p v)
      refine ⟨b,?_⟩
      rw [pow_succ',mul_apply_eq_comp,hb,map_sub,next _ _ _ _ (k+1),next _ _ _ _ k v,
        add_sub_add_left_eq_sub]
  ext v
  have hv := aux m v
  rw [hn,LinearMap.range_zero,Submodule.mem_bot,sub_eq_zero] at hv
  exact hv

theorem congruent (hp : ∀ b, p b ∈ A) (hy : Fixed Y B)
    (hz : ∀ a ∈ A, Y (Z a) - Z (X a) ∈ B) (k : ℕ) (v : V) :
    correct X p Y Z k v - Z v ∈ B := by
  induction k generalizing v with
  | zero => simp [correct]
  | succ k ih =>
    rw [next,map_sub]
    have he : Z v - Z (X (p v)) + Y (correct X p Y Z k (p v)) - Z v =
        Y (correct X p Y Z k (p v) - Z (p v)) + (Y (Z (p v)) - Z (X (p v))) := by
      rw [map_sub]
      abel
    rw [he]
    exact B.add_mem (hy _ (ih _)) (hz _ (hp _))

theorem deep_map (hx : Fixed X A) (hk : LinearMap.ker X ≤ A.map (X^m))
    (hs : ∀ a ∈ A, X (p (X a)) = X a) (k : ℕ) (hle : k ≤ m) :
    A.map (X^k) ≤ (LinearMap.range (Y^k)).comap (correct X p Y Z k) := by
  induction k with
  | zero =>
    intro v _
    rw [Submodule.mem_comap,pow_zero]
    exact ⟨_,rfl⟩
  | succ k ih =>
    rintro _ ⟨a,ha,rfl⟩
    rw [Submodule.mem_comap,pow_succ' X,mul_apply_eq_comp,next,hs _ (hx.power k _ ha),
      sub_self,map_zero,zero_add]
    have hn : p (X ((X^k) a)) - (X^k) a ∈ LinearMap.ker X :=
      LinearMap.mem_ker.mpr (by rw [map_sub,hs _ (hx.power k _ ha),sub_self])
    have hv : p (X ((X^k) a)) ∈ A.map (X^k) :=
      ((A.map (X^k)).sub_mem_iff_left ⟨_,ha,rfl⟩).mp
        (hx.deeper (by omega : k ≤ m) (hk hn))
    obtain ⟨b,hb⟩ := ih (by omega) hv
    exact ⟨b,by rw [pow_succ',mul_apply_eq_comp,hb]⟩

theorem straighten (hx : Fixed X A) (hy : Fixed Y B) (hk : LinearMap.ker X ≤ A.map (X^m))
    (hn : Y^m = 0) (hz : ∀ a ∈ A, Y (Z a) - Z (X a) ∈ B) :
    ∃ T ∈ intertwine A X Y, ∀ v, T v - Z v ∈ B := by
  obtain ⟨p,hp,hs⟩ := section_on X A
  have hs' (a) (ha : a ∈ A) : X (p (X a)) = X a := hs _ ⟨_,ha,rfl⟩
  let T := correct X p Y Z m
  refine ⟨T,intertwines.mpr ?_,congruent Z hp hy hz m⟩
  intro a ha
  have hv : p (X a) - a ∈ LinearMap.ker X :=
    LinearMap.mem_ker.mpr (by rw [map_sub,hs' _ ha,sub_self])
  have hz' : T (p (X a) - a) ∈ LinearMap.range (Y^m) :=
    deep_map Z hx hk hs' m le_rfl (hk hv)
  rw [hn,LinearMap.range_zero,Submodule.mem_bot,map_sub,sub_eq_zero] at hz'
  change Y (T a) = correct X p Y Z m (X a)
  rw [← stationary Z X p Y hn,next,hs' _ ha,sub_self,map_zero,zero_add]
  exact congrArg Y hz'.symm

end HilbertQuarter.Join
