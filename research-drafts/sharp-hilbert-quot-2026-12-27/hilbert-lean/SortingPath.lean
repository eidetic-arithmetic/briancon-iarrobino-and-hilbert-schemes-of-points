import FirstThree

/-!
# A polynomial path that sorts variable orders

The interpolation point is at t=1. Multiplying the original actions by
t² first makes the entire path polynomial, including the lifted coefficients
on the first two or three available coordinates.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Polynomial Finset
variable {K U : Type} [Field K]

def scalar : K →+* K[X][X] := C.comp C
def time : K[X][X] := C X

def raw (w : U → ℕ) (τ : Slope) (b : Bool) (c : K) (f g v : U → K) (i : U) : K[X][X] :=
  time^3 * (scalar (v i) * X ^ w i) +
    ((1-time)*time^2*X^τ.d) * scalar (f i) +
    ((1-time)*time^(2-target b)*scalar c*X^τ.a) * scalar (g i)

variable [Fintype U]

def blend (z : U → K) (l : ℕ) (v : U → K[X][X]) : K[X][X] :=
  ∑ i, scalar (z i ^ l) * v i

def sorted (z : U → K) (w : U → ℕ) (τ : Slope) (b : Bool) (c : K)
    (f g v : U → K) (l : ℕ) : K[X][X] :=
  time^(l+1) * blend z l (fun i => scalar (v i) * X ^ w i) +
    (1-time)*time^l*X^τ.d * scalar (moment z l f) +
    (1-time)*time^(l-target b)*scalar c*X^τ.a * scalar (moment z l g)

variable {w : U → ℕ} {τ : Slope} {b : Bool} {c : K} {z f g v : U → K}

theorem raw_order (h : Moments z w τ b f g) (i : U) :
    X ^ w i ∣ raw w τ b c f g v i := by
  unfold raw
  refine dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) ?_) ?_
  · by_cases hf : f i = 0
    · simp [hf]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (h.small i hf)) _) _
  · by_cases hg : g i = 0
    · simp [hg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (h.large i hg)) _) _

omit [Fintype U] in
theorem raw_one (w : U → ℕ) (τ : Slope) (b : Bool) (c : K) (f g v : U → K) (i : U) :
    (raw w τ b c f g v i).map (aeval (1 : K)).toRingHom = C (v i) * X ^ w i := by
  simp [raw,scalar,time,Polynomial.map_add,Polynomial.map_mul]

private theorem raw_blend (z : U → K) (l : ℕ) (w : U → ℕ) (τ : Slope)
    (b : Bool) (c : K) (f g v : U → K) :
    blend z l (raw w τ b c f g v) =
      time^3 * blend z l (fun i => scalar (v i) * X ^ w i) +
        (1-time)*time^2*X^τ.d * scalar (moment z l f) +
        (1-time)*time^(2-target b)*scalar c*X^τ.a * scalar (moment z l g) := by
  simp only [blend,raw,moment,map_sum,_root_.map_mul,mul_add,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem sorted_eq (h : Moments z w τ b f g) (l : ℕ) :
    time^2 * sorted z w τ b c f g v l = time^l * blend z l (raw w τ b c f g v) := by
  rw [raw_blend,sorted]
  by_cases hl : l < target b
  · rw [h.lower l hl,_root_.map_zero]
    ring
  have ht : target b ≤ 2 := by unfold target; split <;> omega
  have he : (time : K[X][X])^2*time^(l-target b) = time^l*time^(2-target b) := by
    rw [← pow_add,← pow_add,show 2+(l-target b) = l+(2-target b) by omega]
  linear_combination (1-time)*scalar c*X^τ.a*scalar (moment z l g)*he

def start (τ : Slope) (b : Bool) (c : K) : Dir → K[X]
  | .u => X ^ τ.d
  | .y => if b then 0 else C c * X^τ.a
  | .x => if b then C c * X^τ.a else 0

theorem sorted_zero (h : Moments z w τ b f g) (j : Dir) :
    (sorted z w τ b c f g v j.rank).map (aeval (0 : K)).toRingHom = start τ b c j := by
  have hz : moment z 0 g = 0 := h.lower _ (by unfold target; split <;> omega)
  have he := h.last
  have hy := h.lower 1
  cases b <;> cases j <;>
    simp [time,scalar,sorted,Dir.rank,Polynomial.map_add,Polynomial.map_mul,target,start,h.one,
      hz] at he hy ⊢ <;> simp [*]

end HilbertQuarter.Branch
