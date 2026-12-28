import OnePlane
import GluingCost
import GenericFlag

/-!
# The two-plane bound

Flag choices on the two components pay for the mixed graph. The price
depends on orders and the assignment to planes only, never on padding.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join Plucker
variable {K F : Type} [Field K] [Field F] [Algebra K F] {P Q : List (Ray K)} {h m : ℕ}

theorem secondary_end (F : Type) [Field F] {m : ℕ} (hm : ∀ i ∈ P, i.len ≤ m) :
    secondary F P ^ m = 0 := by
  induction P with
  | nil =>
    change (0 : End F (Empty → F))^m = 0
    exact Subsingleton.elim _ _
  | cons i P ih =>
    change block (i.u F) (secondary F P) ^ m = 0
    have hi := (hm i List.mem_cons_self).trans (Nat.le_mul_of_pos_right m i.hd)
    rw [block_pow,i.u_eq,nil hi,ih (fun j hj => hm _ (List.mem_cons_of_mem _ hj)),block_zero]

def energy (P : List (Ray K)) := 2 * planeFee P + widthSum P

theorem corrected (hK : Generic.Ample K F) (hp : Ready h P)
    {A : Submodule F (Ambient F P)}
    (ha : ∀ v, (primaryAction F P ^ h) v ∈ A)
    (hs : PowerProfile.Stable (secondary F P) A (A.map (primaryAction F P)))
    (hm : secondary F P ^ m = 0) :
    2 * price K A + PowerProfile.extra (secondary F P) A (A.map (primaryAction F P)) m +
      (finrank F A - finrank F (A.map (primaryAction F P))) ≤ energy P := by
  obtain ⟨C,hC,z,hz,hf⟩ := Generic.full hs hm hK (plane_rat F P).1
  have hc : price K A + z ≤ planeFee P := Nat.cast_le.mp (hz.trans (one_plane hp ha hC))
  have hr := LinearIndex.rank_null A (primaryAction F P)
  have he := Submodule.finrank_mono (inf_le_right :
    A ⊓ LinearMap.ker (primaryAction F P) ≤ LinearMap.ker (primaryAction F P))
  rw [plane_width F hp] at he
  unfold energy
  omega

private theorem combine {a b c d u v p q e f : ℕ}
    (h1 : 2*b + u + p ≤ e) (h2 : 2*c + v + q ≤ f)
    (h3 : 2*d ≤ u+v+(p+q)) (h4 : a ≤ b+c+d) : 2*a ≤ e+f := by omega

theorem two_planes (hK : Generic.Ample K F) (hp : Ready h P) (hq : Ready h Q)
    {W : Submodule F (Pts P ⊕ Pts Q → F)}
    (hw : ∀ v, (block (primaryAction F P) (primaryAction F Q) ^ h) v ∈ W)
    (hu : Fixed (block (secondary F P) (secondary F Q)) W)
    (hx : Fixed (block (primaryAction F P) 0) W)
    (hy : Fixed (block 0 (primaryAction F Q)) W) :
    2 * price K W ≤ energy P + energy Q := by
  let m := ((P ++ Q).map Ray.len).sum
  have hl (i) (hi : i ∈ P ++ Q) : i.len ≤ m :=
    List.single_le_sum (fun k _ => Nat.zero_le k) _ (List.mem_map_of_mem hi)
  have hm := secondary_end F (m := m) (P := P) fun i hi => hl i (List.mem_append_left _ hi)
  have hn := secondary_end F (m := m) (P := Q) fun i hi => hl i (List.mem_append_right _ hi)
  rw [block_pow] at hw
  have ha (v) : (primaryAction F P ^ h) v ∈ proj W := ⟨_,hw (pair v 0),rfl⟩
  have hb (v) : (primaryAction F Q ^ h) v ∈ inter W := by
    have hz := hw (vertical v)
    rw [block_vert] at hz
    exact hz
  have hk : LinearMap.ker (primaryAction F Q) ≤ inter W := by
    intro v hv
    obtain ⟨a,rfl⟩ := plane_padded F hq hv
    exact hb _
  have hs := step_stable hx.components.1 hu.components.1 (plane_comm F P)
  have ht := step_stable hy.components.2 hu.components.2 (plane_comm F Q)
  have h1 := corrected hK hp ha hs hm
  have h2 := corrected hK hq hb ht hn
  have h3 := PowerProfile.correction hs ht hm hn
  have h4 := glue K (plane_rat F P).1 (plane_rat F Q).1
    (plane_rat F P).2 (plane_rat F Q).2 (plane_comm F P) (plane_comm F Q) hu hx hy hk hm
  rw [← price_cast,← price_cast,← price_cast,← Nat.cast_add,← Nat.cast_add,Nat.cast_le] at h4
  exact combine h1 h2 h3 h4

end HilbertQuarter.Branch
