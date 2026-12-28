import SeriesMatrix

/-!
# Sorting by the first three moments

A single triple of linear combinations of the variables works for the
whole family, including ties and differing orders among the pieces.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Finset
variable {K U : Type} [Field K] [Fintype U] [DecidableEq U]

def Dir.rank : Dir → ℕ
  | .u => 0
  | .y => 1
  | .x => 2

def target (b : Bool) : ℕ := if b then 2 else 1

def Allowed (w : U → ℕ) (τ : Slope) (b : Bool) :=
  ∃ i j, i ≠ j ∧ w i ≤ τ.d ∧ w i ≤ τ.a ∧ w j ≤ τ.a ∧
    (b = true → ∃ k, i ≠ k ∧ j ≠ k ∧ w k ≤ τ.a)

def moment (z : U → K) (l : ℕ) (g : U → K) := ∑ i, (z i)^l * g i

def line (z : U → K) (i j : U) (k : U) :=
  ((if i = k then (1 : K) else 0) - (if j = k then 1 else 0)) / (z i - z j)

theorem moment_line (z : U → K) (l : ℕ) (i j : U) :
    moment z l (line z i j) = (z i ^ l - z j ^ l) / (z i - z j) := by
  simp [moment,line,← mul_assoc,div_eq_mul_inv,← Finset.sum_mul,mul_sub,sum_sub_distrib,mul_ite]

theorem line_moments {z : U → K} (hz : Function.Injective z) {i j : U} (he : i ≠ j) :
    moment z 0 (line z i j) = 0 ∧ moment z 1 (line z i j) = 1 ∧
      moment z 2 (line z i j) = z i + z j := by
  have hn := sub_ne_zero.mpr (hz.ne he)
  simp only [moment_line,pow_zero,sub_self,zero_div,pow_one,div_self hn,true_and]
  apply (div_eq_iff hn).mpr
  ring

structure Moments (z : U → K) (w : U → ℕ) (τ : Slope) (b : Bool) (f g : U → K) : Prop where
  small : ∀ i, f i ≠ 0 → w i ≤ τ.d
  large : ∀ i, g i ≠ 0 → w i ≤ τ.a
  one : moment z 0 f = 1
  lower : ∀ l, l < target b → moment z l g = 0
  last : moment z (target b) g = 1

theorem moments {w : U → ℕ} {τ : Slope} {b : Bool} {z : U → K}
    (hz : Function.Injective z) (hs : Allowed w τ b) :
    ∃ f g, Moments z w τ b f g := by
  obtain ⟨i,j,hij,hid,hi,hj,hk⟩ := hs
  let f := fun u => if i = u then (1 : K) else 0
  have hf (u) (hu : f u ≠ 0) : w u ≤ τ.d := by
    have he : i = u := by by_contra hn; simp [f,hn] at hu
    rwa [← he]
  have he : moment z 0 f = 1 := by simp [moment,f]
  obtain ⟨h0,h1,h2⟩ := line_moments hz hij
  have hl (u) (hu : τ.a < w u) : i ≠ u ∧ j ≠ u :=
    ⟨fun e => hu.not_ge (e ▸ hi),fun e => hu.not_ge (e ▸ hj)⟩
  cases b with
  | false =>
    refine ⟨f,line z i j,hf,?_,he,?_,h1⟩
    · intro u hu
      by_contra! h
      exact hu (by simp [line,(hl u h).1,(hl u h).2])
    · intro l h
      exact (show l = 0 from by change l < 1 at h; omega).symm ▸ h0
  | true =>
    obtain ⟨k,hik,hjk,hk'⟩ := hk rfl
    let g := fun u => (line z i j u - line z i k u) / (z j - z k)
    have hm (l) : moment z l g = (moment z l (line z i j)-moment z l (line z i k))/(z j-z k) := by
      simp only [moment,g,← mul_assoc,div_eq_mul_inv,← Finset.sum_mul,mul_sub,sum_sub_distrib]
    obtain ⟨k0,k1,k2⟩ := line_moments hz hik
    refine ⟨f,g,hf,?_,he,?_,?_⟩
    · intro u hu
      by_contra! h
      have hku : k ≠ u := fun e => h.not_ge (e ▸ hk')
      exact hu (by simp [g,line,(hl u h).1,(hl u h).2,hku])
    · intro l h
      change l < 2 at h
      interval_cases l <;> simp [hm,h0,h1,k0,k1]
    · change moment z 2 g = 1
      rw [hm,h2,k2,add_sub_add_left_eq_sub,div_self (sub_ne_zero.mpr (hz.ne hjk))]

end HilbertQuarter.Branch
