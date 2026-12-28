import MeshRoot
import MeshCentralSelect

/-!
# Selecting a finite mesh at a uniform scale on actual staircases
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Sample Staircase Finset
open scoped Classical
variable {U : Type} [Fintype U] [DecidableEq U] {m e n : ℕ} (u : U ≃ Fin (m+1))
  {O : Finset (Idx U e n)} (j : Fin e)

theorem normalized_root_mass (T b ℓ A : ℕ) (hb : T+1 ≤ b) (hℓ : ℓ*A ≤ b)
    (hsize : size O j ≤ (2*2^b)^(m+1)) (ho : Down O) :
    ∑ i, slope (fun x => (height u O j x : ℝ))
      (width A (2^ℓ) (2^(b+T-ℓ*A)) 0) (fun _ => rootOrigin b T) i ≤
        (m : ℝ) * rootHeightFactor m T := by
  have hwin (x y : Fin m → ℕ) (hx : ∀ i, rootOrigin b T ≤ x i)
      (_ : ∀ i, rootOrigin b T ≤ y i) :
      (height u O j x : ℝ) - (height u O j y : ℝ) ≤
        (rootHeightFactor m T : ℝ) * (2:ℝ)^b := by
    have hx' := root_height u ho hb hsize x hx
    have hg : 0 ≤ (height u O j y : ℝ) := Nat.cast_nonneg _
    exact (sub_le_self _ hg).trans (by exact_mod_cast hx')
  refine (cubeMass_le_of_range_above A (2^ℓ) (2^(b+T-ℓ*A)) _
    (fun x => (height u O j x : ℝ)) (by positivity) (by positivity) hwin).trans ?_
  rw [width_power b T ℓ A (hℓ.trans (Nat.le_add_right _ _)),Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : (0:ℝ) < rootSpan b T := by unfold rootSpan; positivity
  apply (div_le_iff₀ he).mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold rootSpan
  push_cast
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem last_width_divides (b T ℓ A c z : ℕ) (hb : ℓ*A+c ≤ b) :
    2^c ∣ width A (2^ℓ) (2^(b+T-ℓ*A)) z := by
  apply dvd_mul_of_dvd_right _ _
  apply pow_dvd_pow
  omega


def lastWidth (b T ℓ A : ℕ) := 2^(b+T-ℓ*A)

theorem least_scale (b T ℓ A : ℕ) (hb : ℓ*A ≤ b) :
    2^b ≤ 2^(ℓ*A)*lastWidth b T ℓ A := by
  unfold lastWidth
  rw [← pow_add,Nat.add_sub_of_le (hb.trans (Nat.le_add_right _ _))]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

theorem choose_radius (T D ℓ A r : ℕ) [NeZero D] (hr : 0 < r) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀,
      ∃ ρ : ℕ, r*ρ ≤ lastWidth b T ℓ A ∧ ρ ≤ 2^(b-(T+2)) ∧
      ∀ {e' n' : ℕ} {O : Finset (Idx U e' n')} (_ho : Down O) {x : Idx U e' n'},
        x ∈ band O (grid D O) → central b T x →
          last u x < height u O x.1 (fun i => base u x i - ρ) + ρ ∧
          height u O x.1 (fun i => base u x i + ρ) ≤ last u x + ρ := by
  let q := 2^(ℓ*A+T+2)*r
  obtain ⟨N₀,hN⟩ := band_near u D (2^T) q
  refine ⟨max (max N₀ (ℓ*A)) (T+2),?_⟩
  intro b hb
  have hbT : T+2 ≤ b := (le_max_right _ _).trans hb
  have hbA : ℓ*A ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hbN : N₀ ≤ 2^b := ((le_max_left _ _).trans ((le_max_left _ _).trans hb)).trans
    (Nat.lt_two_pow_self).le
  obtain ⟨ρ,hρ,hband⟩ := hN (2^b) hbN
  have hu : r*ρ ≤ lastWidth b T ℓ A := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (2:ℕ)^(ℓ*A) by positivity)
    calc
      _ ≤ q*ρ := by
        unfold q
        rw [← mul_assoc]
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2^b := hρ
      _ ≤ _ := least_scale b T ℓ A hbA
  have hv : ρ ≤ 2^(b-(T+2)) := by
    have hp : 2^(T+2)*ρ ≤ 2^b := by
      refine le_trans ?_ hρ
      unfold q
      have hle : 2^(T+2) ≤ 2^(ℓ*A+T+2)*r :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans
          (Nat.le_mul_of_pos_right _ hr)
      exact Nat.mul_le_mul_right _ hle
    rw [← show 2^(T+2)*2^(b-(T+2)) = (2:ℕ)^b by rw [← pow_add,Nat.add_sub_of_le hbT]] at hp
    exact Nat.le_of_mul_le_mul_left hp (by positivity)
  refine ⟨ρ,hu,hv,?_⟩
  intro e' n' O ho x hx hcentral
  apply hband ho hx
  intro i
  have hh := (central_coord hcentral i).2
  rw [← pow_add,add_comm T b]
  exact hh.le.trans (Nat.sub_le _ _)


theorem root_shift {b T ρ : ℕ} (hb : T+2 ≤ b) (hρ : ρ ≤ 2^(b-(T+2))) :
    rootOrigin b (T+1) ≤ rootOrigin b T - ρ ∧ ρ ≤ rootOrigin b T := by
  have he : b-(T+1) = (b-(T+2))+1 := by omega
  unfold rootOrigin
  rw [show T+1+1 = T+2 by omega,he,pow_succ]
  have hp : 0 < (2:ℕ)^(b-(T+2)) := by positivity
  omega

set_option maxHeartbeats 1200000 in
theorem root_select (D T ℓ j₀ J r : ℕ) [NeZero D] (hr : 0 < r)
    (hk : 5 ≤ 2^ℓ) (hJ : 0 < J) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ {e' n' : ℕ} {O : Finset (Idx U e' n')},
      Down O → ∀ pos : Fin e',
      size O pos ≤ (2*2^b)^(m+1) →
      let k := 2^ℓ
      let A := j₀+J
      let L := lastWidth b T ℓ A
      let G := height u O pos
      let s := inside (Fib (band O (grid D O)) pos) b T
      let M := (m:ℝ)*rootHeightFactor m T
      ∃ j, j₀ ≤ j ∧ j < A ∧
        ∃ C : CentralReady u s G k j (width A k L (j+1)),
          C.layout.root = (fun _ => rootOrigin b T) ∧ C.layout.position = pos ∧
          C.radius ≤ 2^(b-(T+2)) ∧ r*C.radius ≤ L ∧ C.bound = B ∧
          (∀ p, C.good p → C.fit p =
            cubeSlopes A k L (fun _ => rootOrigin b T) (fun y => (G y:ℝ)) j p) ∧
          C.err = m*(k*(width A k L (j+1):ℝ)*η +
            (width A k L (j+1):ℝ)*(3*B+η)) ∧
          discardedFraction (fun p => ¬C.good p) ≤
            M/B + (((k:ℝ)^m)/detection B η)*(M/J) := by
  let A := j₀+J
  obtain ⟨b₀,hR⟩ := choose_radius u T D ℓ A r hr
  refine ⟨max b₀ (max (T+2) (ℓ*A)),fun b hb e' n' O ho pos hsize => ?_⟩
  let k : ℕ := 2^ℓ
  let L := lastWidth b T ℓ A
  let G := height u O pos
  let s := inside (Fib (band O (grid D O)) pos) b T
  have hbT : T+2 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbA : ℓ*A ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨ρ,hrL,hrn,hbr⟩ := hR b ((le_max_left _ _).trans hb)
  have hrroot : ρ ≤ rootOrigin b T := (root_shift hbT hrn).2
  have hrL' : ρ ≤ L := (Nat.le_mul_of_pos_left _ hr).trans hrL
  have hn (x : s) : x.val.1 = pos := (mem_filter.mp (mem_filter.mp x.property).1).2
  have hmem (x : s) : x.val ∈ band O (grid D O) := (mem_filter.mp (mem_filter.mp x.property).1).1
  have hcentral (x : s) : central b T x.val := (mem_filter.mp x.property).2
  have he := choose_central_level (u := u) (s := s) G (height_antitone u ho)
    (fun _ => rootOrigin b T) pos j₀ J k L ρ hJ hk (by unfold L lastWidth; positivity)
    hrL' (fun _ => hrroot) hn (fun x i => by
      change rootOrigin b T ≤ base u x.val i ∧ base u x.val i < rootOrigin b T+width A k L 0
      unfold k L lastWidth
      rw [width_power b T ℓ A (hbA.trans (Nat.le_add_right _ _))]
      exact root_contains (by omega : T+1≤b) (hcentral x) (u.symm i.castSucc))
    (fun x => by simpa only [G,hn x] using hbr ho (hmem x) (hcentral x))
    hB hη (normalized_root_mass u pos T b ℓ A (by omega) hbA hsize ho)
  obtain ⟨j,hj₀,hj,C,croot,cpos,crad,cB,cfit,cerr,cbad⟩ := he
  exact ⟨j,hj₀,hj,C,croot,cpos,crad.le.trans hrn,
    (Nat.mul_le_mul_left r crad.le).trans hrL,cB,cfit,cerr,cbad⟩

end HilbertQuarter.Mesh
