import HomProfile
import BlockMaps

/-!
# Joining two planes without discarding mixed subspaces

For projection A and vertical intersection B, the graph map Z gives
YZ : A/XA → B/YB. This detects Z modulo B since the kernel of Y is
already in B. The construction works on an arbitrary invariant space.
-/
noncomputable section
namespace HilbertQuarter.Join
open Module Invariant Plucker PowerProfile ChainCost
variable {F K I J : Type} [Field F] [Field K] [Algebra K F]
  {X U : End F (I → F)} {Y D : End F (J → F)}
  {A : Submodule F (I → F)} {B : Submodule F (J → F)}
  {W : Submodule F (I ⊕ J → F)}

theorem step_stable (hx : Fixed X A) (hu : Fixed U A) (hm : Commute X U) :
    PowerProfile.Stable U A (A.map X) := by
  refine ⟨?_,hu,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact hx _ ha
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,hu _ ha,LinearMap.congr_fun hm.eq a⟩

def links (A : Submodule F (I → F)) (B : Submodule F (J → F))
    (X U : End F (I → F)) (Y D : End F (J → F)) :=
  transports A B U D ⊓ transports A B X 0 ⊓ transports A B 0 Y

def multiply (Y : End F (J → F)) : End F (Maps F I J) where
  toFun Z := Y.comp Z
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem link_actions {Z : Maps F I J} (hz : Z ∈ links A B X U Y D) (a) (ha : a ∈ A) :
    D (Z a) - Z (U a) ∈ B ∧ Z (X a) ∈ B ∧ Y (Z a) ∈ B := by
  refine ⟨hz.1.1 _ ha,?_,?_⟩
  · simpa [bracket_apply] using hz.1.2 _ ha
  · simpa [bracket_apply] using hz.2 _ ha

variable [Fintype I] [Fintype J]

theorem glue_rank (ha : PowerProfile.Stable U A (A.map X))
    (hb : PowerProfile.Stable D B (B.map Y)) (hc : Commute Y D)
    (hy : LinearMap.ker Y ≤ B) {m : ℕ} (hm : U^m = 0)
    {Z : Type} [AddCommGroup Z] [Module F Z] (R : Maps F I J →ₗ[F] Z)
    (hr : ∀ f, A ≤ B.comap f → R f = 0) :
    finrank F ((links A B X U Y D).map R) ≤ pairing U A (A.map X) D B (B.map Y) m := by
  apply hom_bound ha hb (multiply Y) _ _ _ R _ hm
  · intro f hf a h
    exact (link_actions hf a h).2.2
  · rintro f hf _ ⟨a,h,rfl⟩
    exact ⟨_,(link_actions hf a h).2.1,rfl⟩
  · intro f hf a h
    exact ⟨_,(link_actions hf a h).1,(map_sub Y _ _).trans (congrArg
      (· - Y (f (U a))) (LinearMap.congr_fun hc.eq (f a)))⟩
  · intro f hf
    apply hr
    intro a h
    obtain ⟨b,hm,he⟩ := hf.2 a h
    have hk : f a - b ∈ LinearMap.ker Y := by
      rw [LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr he.symm
    exact (B.sub_mem_iff_left hm).mp (hy hk)

variable [DecidableEq I] [DecidableEq J]

theorem glue (K : Type) [Field K] [Algebra K F]
    (rx : Rational K X) (ry : Rational K Y) (ru : Rational K U) (rd : Rational K D)
    (hu : Commute X U) (hd : Commute Y D) (hw : Fixed (block U D) W)
    (hx : Fixed (block X 0) W) (hy : Fixed (block 0 Y) W)
    (hk : LinearMap.ker Y ≤ inter W) {m : ℕ} (hm : U^m = 0) :
    cost K W ≤ cost K (proj W) + cost K (inter W) +
      ↑(pairing U (proj W) ((proj W).map X) D (inter W) ((inter W).map Y) m) := by
  obtain ⟨Z,hz⟩ := split W
  let C := fun _ : Unit => W
  let H := links (proj W) (inter W) X U Y D
  have he : ∀ t, Splits (C t) Z := fun _ => hz
  have hs := step_stable hx.components.1 hw.components.1 hu
  have ht := step_stable hy.components.2 hw.components.2 hd
  refine ((member K C ()).trans (graph_bound K he H ?_)).trans ?_
  · intro E hA hB f
    exact ⟨⟨transport_entries ru rd (hA ()) (hB ()) (hz.transports hw) f,
      transport_entries rx (rat_zero K) (hA ()) (hB ()) (hz.transports hx) f⟩,
      transport_entries (rat_zero K) ry (hA ()) (hB ()) (hz.transports hy) f⟩
  · apply add_le_add (add_le_add (constant K Unit (proj W)) (constant K Unit (inter W)))
    apply Nat.cast_le.mpr
    apply glue_rank hs ht hd hk hm
    intro f hf
    exact (read_zero _ _ _).mpr (fun _ => hf)

end HilbertQuarter.Join
