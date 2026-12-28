import MeshScale
import MeshStaircase

/-!
# Uniform normalization of the central rectangle
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Staircase Finset
open scoped Classical
variable {U : Type} [Fintype U] [DecidableEq U] {m e n : ℕ}

def rootOrigin (b T : ℕ) := 2^(b-(T+1))-1
def rootSpan (b T : ℕ) := 2^T * 2^b
def rootHeightFactor (m T : ℕ) := 2^((m+1) + (T+1)*m)

omit [Fintype U] [DecidableEq U] in
theorem root_contains {b T : ℕ} {x : Idx U e n} (hb : T+1 ≤ b) (hx : central b T x) (i : U) :
    rootOrigin b T ≤ exponents x i ∧ exponents x i < rootOrigin b T + rootSpan b T := by
  obtain ⟨h1,h2⟩ := central_coord hx i
  have he : 2^(b-(T+1)) ≤ 2^(b-T) := Nat.pow_le_pow_right (by decide) (by omega)
  have he' : 0 < rootOrigin b T + 1 := Nat.succ_pos _
  have hu : exponents x i < rootSpan b T := by
    unfold rootSpan
    rw [← pow_add,add_comm]
    omega
  exact ⟨(Nat.sub_le_sub_right he 1).trans h1, hu.trans_le (Nat.le_add_left _ _)⟩

theorem root_height (u : U ≃ Fin (m+1)) {O : Finset (Idx U e n)} (ho : Down O) {j : Fin e}
    {b T : ℕ} (hb : T+1 ≤ b) (hsize : size O j ≤ (2*2^b)^(m+1))
    (x : Fin m → ℕ) (hx : ∀ i, rootOrigin b T ≤ x i) :
    height u O j x ≤ rootHeightFactor m T * 2^b := by
  have hw : 0 < 2^(b-(T+1)) := by positivity
  have hp : (2^(b-(T+1)))^m ≤ ∏ i, (x i+1) := by
    rw [← show (∏ _ : Fin m, 2^(b-(T+1))) = (2^(b-(T+1)))^m by simp]
    apply prod_le_prod
    intro i _
    have he := hx i
    unfold rootOrigin at he
    omega
  have h := ((Nat.mul_le_mul_right (height u O j x) hp).trans
    (height_box_le u (j := j) ho x)).trans hsize
  refine Nat.le_of_mul_le_mul_left (h.trans_eq ?_) (pow_pos hw _)
  unfold rootHeightFactor
  rw [show (2*2^b : ℕ) = 2^(1+b) by rw [pow_add,pow_one]]
  rw [← pow_mul,← pow_add,← pow_mul 2 (b-(T+1)) m,← pow_add]
  congr 1
  have he : b-(T+1)+(T+1) = b := Nat.sub_add_cancel hb
  have he' := congrArg (·*m) he
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_succ] at he' ⊢
  omega

theorem width_power (b T ℓ A : ℕ) (h : ℓ*A ≤ b+T) :
    width A (2^ℓ) (2^(b+T-ℓ*A)) 0 = rootSpan b T := by
  unfold width rootSpan
  rw [Nat.sub_zero,← pow_mul,← pow_add,← pow_add,add_comm T b]
  congr 1
  omega


theorem width_refine (A k L j : ℕ) (hj : j ≤ A) :
    k^j * width A k L j = width A k L 0 := by
  unfold width
  rw [Nat.sub_zero,← mul_assoc,← pow_add,Nat.add_sub_of_le hj]

theorem width_last (A k L j : ℕ) (hk : 0 < k) :
    L ≤ width A k L j :=
  Nat.le_mul_of_pos_left _ (pow_pos hk _)

theorem root_large {m b T : ℕ} (hm : 1 ≤ m)
    (h : rootHeightFactor m T + 2^(T+1) + 1 ≤ 2^b) {n : ℕ} (hn : (2^b)^(m+1) ≤ n) :
    rootHeightFactor m T * 2^b + 2^(T+1)*2^b < n := by
  have hb : 0 < 2^b := by positivity
  have he : rootHeightFactor m T + 2^(T+1) < (2^b)^m := by
    refine (Nat.lt_of_succ_le h).trans_le ?_
    simpa using (pow_le_pow_right₀ hb (show 1 ≤ m by omega))
  rw [← Nat.add_mul]
  exact (Nat.mul_lt_mul_of_pos_right he hb).trans_le (by simpa only [pow_succ] using hn)

theorem root_horizontal_trunc {b T n : ℕ} (h : 2^(T+1)*2^b < n) :
    rootOrigin b T + rootSpan b T < n := by
  have he : rootOrigin b T ≤ rootSpan b T := by
    unfold rootOrigin rootSpan
    rw [← pow_add]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hh : rootSpan b T + rootSpan b T = 2^(T+1)*2^b := by
    unfold rootSpan
    rw [pow_succ]
    ring
  exact ((Nat.add_le_add_right he _).trans_eq hh).trans_lt h


theorem root_parent_fraction (b T ℓ A j : ℕ)
    (hb : T+1 ≤ b) (hj : j ≤ A) (h : ℓ*A ≤ b+T) :
    (width A (2^ℓ) (2^(b+T-ℓ*A)) j : ℝ)/(rootOrigin b T+1) =
      (2:ℝ)^(2*T+1)/(2:ℝ)^(ℓ*j) := by
  have hr : rootOrigin b T+1 = 2^(b-(T+1)) := by
    unfold rootOrigin
    have he : 0 < (2:ℕ)^(b-(T+1)) := by positivity
    omega
  have he := width_refine A (2^ℓ) (2^(b+T-ℓ*A)) j hj
  rw [width_power b T ℓ A h] at he
  have he' : (2:ℝ)^(ℓ*j) * (width A (2^ℓ) (2^(b+T-ℓ*A)) j : ℝ) =
      (2:ℝ)^T * (2:ℝ)^b := by
    rw [pow_mul]
    exact_mod_cast he
  have hw : (0:ℝ)<(2:ℝ)^(ℓ*j) := by positivity
  have hp' : (width A (2^ℓ) (2^(b+T-ℓ*A)) j : ℝ) =
      (2:ℝ)^T*(2:ℝ)^b/((2:ℝ)^(ℓ*j)) := (eq_div_iff hw.ne').mpr (by rw [mul_comm]; exact he')
  have hh : (2:ℝ)^b = (2:ℝ)^(b-(T+1))*(2:ℝ)^(T+1) := by
    rw [← pow_add,Nat.sub_add_cancel hb]
  rw [← Nat.cast_one,← Nat.cast_add,hr,Nat.cast_pow,Nat.cast_ofNat,hp',hh]
  rw [show 2*T+1 = T+(T+1) by omega,pow_add]
  have hpos : (0:ℝ) < (2:ℝ)^(b-(T+1)) := by positivity
  field_simp
  rw [pow_add (2:ℝ) T (T+1),pow_succ (2:ℝ) T]
  ring

end HilbertQuarter.Mesh
