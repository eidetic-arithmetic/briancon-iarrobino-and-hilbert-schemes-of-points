import MeshAssignment
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sharp common-price bounds with a common denominator

After rescaling the ticket sums, the first (d) entries of either
tail supply the squared mass that enters the sharp price inequality.
-/
noncomputable section
namespace HilbertQuarter.MeshScore
open Dual

private theorem half_bounds {x y L R : ℝ} (hL : x^2 ≤ L) (hR : y^2 ≤ R) :
    0 ≤ (L+R)/2 ∧ x*y ≤ (L+R)/2 ∧ (x+y)^2/4 ≤ (L+R)/2 := by
  have h := sq_nonneg (x-y)
  constructor
  · nlinarith [sq_nonneg x,sq_nonneg y]
  constructor <;> nlinarith

private theorem even_price {q : ℕ} {x y L R S : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ (L+R)/2)
    (ha : S ≤ (x*y)^q*y*L) (hb : S ≤ (x*y)^q*x*R) :
    S ≤ (x*y)^q * (x+y) * ((L+R)/2)/2 := by
  by_cases hz : x+y = 0
  · have hy' : y = 0 := by linarith
    have hx' : x = 0 := by linarith
    simpa [hx',hy'] using ha
  have hpos : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz)
  have hxy : 0 ≤ x*y := mul_nonneg hx hy
  have hL := mul_le_mul_of_nonneg_left ha hx
  have hR := mul_le_mul_of_nonneg_left hb hy
  have hp : 0 ≤ (x*y)^q := pow_nonneg hxy _
  apply le_of_mul_le_mul_right _ hpos
  calc
    S*(x+y) ≤ (x*y)^q * (x*y*(L+R)) := by
      nlinarith only [hL,hR]
    _ ≤ (x*y)^q * ((x+y)^2/4*(L+R)) := by
      apply mul_le_mul_of_nonneg_left _ hp
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith [sq_nonneg (x-y)]
    _ = _ := by ring

/-- Both parity cases have the same sharp ticket bound. A large ticket
score forces almost all energy to lie in the first unit of scaled time. -/
theorem scalar {q p : ℕ} {x y L R S : ℝ} (hp : q+1 ≤ p) (hq : p ≤ q+2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ S) (hL : x^2 ≤ L) (hR : y^2 ≤ R)
    (ha : S ≤ x^(p-1)*y^(q+1)*L) (hb : S ≤ x^p*y^q*R) :
    S^2 ≤ ((L+R)/2)^(p+(q+1)+1) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        (1-ε^2) * ((L+R)/2)^(p+(q+1)+1) ≤ S^2 →
        (1-ε)*2*(L+R) ≤ (x+y)^2 := by
  let e := (L+R)/2
  obtain ⟨he,hxy,harea⟩ := half_bounds hL hR
  change 0 ≤ e at he
  change x*y ≤ e at hxy
  change (x+y)^2/4 ≤ e at harea
  have hpw := pow_le_pow_left₀ (mul_nonneg hx hy) hxy q
  have hmass : 0 ≤ (x+y)/2 := by positivity
  have hL' := le_trans (sq_nonneg x) hL
  have hR' := le_trans (sq_nonneg y) hR
  have hprod : L*R ≤ e^2 := by dsimp [e]; nlinarith [sq_nonneg (L-R)]
  rcases (show p = q+1 ∨ p = q+2 by omega) with rfl | rfl
  · rw [show q+1-1 = q by omega, pow_succ y,
      show x^q*(y^q*y)*L = (x*y)^q*y*L by rw [mul_pow]; ring] at ha
    rw [pow_succ x, show x^q*x*y^q*R = (x*y)^q*x*R by rw [mul_pow]; ring] at hb
    have ht := even_price hx hy he (by simpa only [mul_assoc] using ha) hb
    have hu : S ≤ e^(q+1)*((x+y)/2) := ht.trans (by
      rw [pow_succ]
      calc
        (x*y)^q * (x+y) * e / 2 = (x*y)^q * (e*((x+y)/2)) := by ring
        _ ≤ e^q * (e*((x+y)/2)) := mul_le_mul_of_nonneg_right hpw (mul_nonneg he hmass)
        _ = _ := by ring)
    have hv := pow_le_pow_left₀ hs hu 2
    rw [mul_pow,← pow_mul] at hv
    rw [show q+1+(q+1)+1 = (q+1)*2+1 by omega, pow_succ]
    refine ⟨hv.trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_left (by rw [show ((x+y)/2)^2 = (x+y)^2/4 by ring]; exact harea) (pow_nonneg he _)
    · intro ε hε hε₁ hnear
      rcases he.eq_or_lt with heq | hepos
      · have hzero : L+R = 0 := by dsimp [e] at heq; linarith
        simp [hzero,sq_nonneg]
      have hineq : (1-ε^2)*e ≤ ((x+y)/2)^2 := by
        apply le_of_mul_le_mul_left _ (pow_pos hepos ((q+1)*2))
        calc
          e^((q+1)*2)*((1-ε^2)*e) = (1-ε^2)*(e^((q+1)*2)*e) := by ring
          _ ≤ S^2 := hnear
          _ ≤ _ := hv
      have hmix := mul_le_mul_of_nonneg_right (show ε^2 ≤ ε by nlinarith) he
      dsimp [e] at hineq hmix
      nlinarith only [hineq,hmix]
  · rw [show q+2-1 = q+1 by omega, ← mul_pow, pow_succ] at ha
    rw [pow_add x q 2,
      show x^q*x^2*y^q*R = (x*y)^q*(x^2*R) by rw [mul_pow]; ring] at hb
    have hS₁ : S ≤ e^q*(L*R) := hb.trans (by
      apply mul_le_mul hpw (mul_le_mul_of_nonneg_right hL hR') (mul_nonneg (sq_nonneg _) hR')
      exact pow_nonneg he _)
    have hS₂ : S ≤ e^q*(x*y*L) := by
      calc
        S ≤ (x*y)^q*(x*y*L) := by simpa only [mul_assoc] using ha
        _ ≤ _ := mul_le_mul_of_nonneg_right hpw (mul_nonneg (mul_nonneg hx hy) hL')
    have hsharp : S ≤ e^(q+2) := by
      rw [pow_add]
      exact hS₁.trans (mul_le_mul_of_nonneg_left hprod (pow_nonneg he _))
    rw [show q+2+(q+1)+1 = (q+2)*2 by omega,pow_mul]
    refine ⟨pow_le_pow_left₀ hs hsharp 2,?_⟩
    intro ε hε hε₁ hnear
    rcases he.eq_or_lt with heq | hepos
    · have hzero : L+R = 0 := by dsimp [e] at heq; linarith
      simp [hzero,sq_nonneg]
    have hh : (1-ε^2)*e^(q+2) ≤ S := by
      apply le_of_mul_le_mul_right _ (pow_pos hepos (q+2))
      calc
        (1-ε^2)*e^(q+2)*e^(q+2) = (1-ε^2)*(e^(q+2))^2 := by ring
        _ ≤ S^2 := hnear
        _ ≤ S*e^(q+2) := by nlinarith only [mul_le_mul_of_nonneg_left hsharp hs]
    have hfactor {z : ℝ} (hz : S ≤ e^q*z) : (1-ε^2)*e^2 ≤ z := by
      apply le_of_mul_le_mul_left _ (pow_pos hepos q)
      calc
        e^q*((1-ε^2)*e^2) = (1-ε^2)*e^(q+2) := by rw [pow_add]; ring
        _ ≤ S := hh
        _ ≤ _ := hz
    have hLR := hfactor hS₁
    have hxyL := hfactor hS₂
    have hdev : (L-e)^2 ≤ (ε*e)^2 := by
      rw [show R = 2*e-L by dsimp [e]; ring] at hLR
      nlinarith only [hLR]
    have hLe : L ≤ (1+ε)*e := by
      by_contra! h
      have hm := mul_pos (show 0 < L-e-ε*e by linarith)
        (show 0 < L-e+ε*e by linarith [mul_nonneg hε he])
      nlinarith only [hdev,hm]
    have hab : (1-ε)*e ≤ x*y := by
      apply le_of_mul_le_mul_right _ (mul_pos (by linarith) hepos : 0 < (1+ε)*e)
      calc
        (1-ε)*e * ((1+ε)*e) = (1-ε^2)*e^2 := by ring
        _ ≤ x*y*L := hxyL
        _ ≤ _ := mul_le_mul_of_nonneg_left hLe (mul_nonneg hx hy)
    dsimp [e] at hab
    nlinarith only [hab,sq_nonneg (x-y)]

private theorem dot_prefix (f : Trace) (d : ℕ)
    (h : ∀ t < d, f t = f 0) : dot d f f = d * f 0^2 := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    rw [dot,ih (fun t ht => h t (by omega)),h d (by omega),Nat.succ_mul,pow_two]

private theorem dot_mono (f : Trace) {d T : ℕ} (h : d ≤ T) : dot d f f ≤ dot T f f := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (ih (by omega)).trans (Nat.le_add_right _ _)

private theorem initial_left {I : Type*} [DecidableEq I] (s : Finset I)
    (A B : I → ℕ) (side : I → Bool) {d t : ℕ} (ht : t < d) (hA : ∀ i ∈ s, d ≤ A i) :
    left (MeshAssignment.plan s A B side) t = left (MeshAssignment.plan s A B side) 0 := by
  simp only [MeshAssignment.left_plan,MeshAssignment.tail]
  exact Finset.sum_congr rfl fun i hi => by
    simp [cut,show t < A i from ht.trans_le (hA i hi),(Nat.zero_lt_of_lt (ht.trans_le (hA i hi)))]

private theorem initial_right {I : Type*} [DecidableEq I] (s : Finset I)
    (A B : I → ℕ) (side : I → Bool) {d t : ℕ} (ht : t < d) (hB : ∀ i ∈ s, d ≤ B i) :
    right (MeshAssignment.plan s A B side) t = right (MeshAssignment.plan s A B side) 0 := by
  simp only [MeshAssignment.right_plan,MeshAssignment.tail]
  exact Finset.sum_congr rfl fun i hi => by
    simp [cut,show t < B i from ht.trans_le (hB i hi),(Nat.zero_lt_of_lt (ht.trans_le (hB i hi)))]

theorem area {I : Type*} [DecidableEq I] (s : Finset I)
    (A B : I → ℕ) (side : I → Bool) (hA : ∀ i ∈ s, 0 < A i) (hB : ∀ i ∈ s, 0 < B i) :
    left (MeshAssignment.plan s A B side) 0 + right (MeshAssignment.plan s A B side) 0 =
      s.card := by
  simp only [MeshAssignment.left_plan,MeshAssignment.right_plan,MeshAssignment.tail,← Finset.sum_add_distrib]
  trans ∑ i ∈ s, 1
  · apply Finset.sum_congr rfl
    intro i hi
    cases side i <;> simp [cut,hA i hi,hB i hi]
  · simp

def scaled (d p q T : ℕ) (z : Plan) : ℝ :=
  Real.sqrt d ^ (p+q-1) * Prices.score p q (Prices.tickets (left z) T) (Prices.tickets (right z) T)

/-- The ticket score uses the common denominator through the flat
prefix of length (d). The area is the number of copies times (d). -/
theorem plan {I : Type*} [DecidableEq I] (s : Finset I) (A B : I → ℕ) (side : I → Bool)
    {p q d T : ℕ} (hp : q+1 ≤ p) (hq : p ≤ q+2) (hd : 0 < d) (hT : d ≤ T)
    (hA : ∀ i ∈ s, d ≤ A i) (hB : ∀ i ∈ s, d ≤ B i) :
    let z := MeshAssignment.plan s A B side
    (scaled d p (q+1) T z)^2 ≤ ((energy T z : ℝ)/2)^(p+(q+1)+1) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        (1-ε^2) * ((energy T z : ℝ)/2)^(p+(q+1)+1) ≤ (scaled d p (q+1) T z)^2 →
        (1-ε)*2*(energy T z : ℝ) ≤ (d : ℝ) * (s.card : ℝ)^2 := by
  let z := MeshAssignment.plan s A B side
  let f := left z
  let g := right z
  let L : ℝ := dot T f f
  let R : ℝ := dot T g g
  let c := Real.sqrt d
  let x := c * f 0
  let y := c * g 0
  let S := scaled d p (q+1) T z
  have hc : c^2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have hL : x^2 ≤ L := by
    dsimp [x,L]
    rw [mul_pow,hc]
    exact_mod_cast (dot_prefix f d (fun t ht => initial_left s A B side ht hA)).symm.le.trans (dot_mono f hT)
  have hR : y^2 ≤ R := by
    dsimp [y,R]
    rw [mul_pow,hc]
    exact_mod_cast (dot_prefix g d (fun t ht => initial_right s A B side ht hB)).symm.le.trans (dot_mono g hT)
  have hf := Prices.tickets_le f T (f 0) (fun t _ => Prices.left_anti z 0 t (Nat.zero_le _))
  have hg := Prices.tickets_le g T (g 0) (fun t _ => Prices.right_anti z 0 t (Nat.zero_le _))
  have haNat := Prices.score_left (p-1) (q+1) (f 0) (g 0) _ _ hf hg
  rw [show p-1+1 = p by omega,Prices.sum_tickets] at haNat
  have hbNat := Prices.score_right p q (f 0) (g 0) _ _ hf hg
  rw [Prices.sum_tickets] at hbNat
  have ha : S ≤ x^(p-1)*y^(q+1)*L := by
    unfold S scaled x y
    rw [mul_pow,mul_pow,show p+(q+1)-1 = (p-1)+(q+1) by omega,pow_add]
    calc
      _ ≤ c^(p-1)*c^(q+1) * ((f 0 : ℝ)^(p-1)*(g 0 : ℝ)^(q+1)*L) :=
        mul_le_mul_of_nonneg_left (by dsimp [L]; exact_mod_cast haNat) (by positivity)
      _ = _ := by ring
  have hb : S ≤ x^p*y^q*R := by
    unfold S scaled x y
    rw [mul_pow,mul_pow,show p+(q+1)-1 = p+q by omega,pow_add]
    calc
      _ ≤ c^p*c^q * ((f 0 : ℝ)^p*(g 0 : ℝ)^q*R) :=
        mul_le_mul_of_nonneg_left (by dsimp [R]; exact_mod_cast hbNat) (by positivity)
      _ = _ := by ring
  have hx : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hy : 0 ≤ y := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hs : 0 ≤ S := by unfold S scaled; positivity
  have he : L+R = (energy T z : ℝ) := by simp [L,R,energy,pair,f,g]
  have hareaNat := area s A B side
    (fun i hi => hd.trans_le (hA i hi)) (fun i hi => hd.trans_le (hB i hi))
  have harea : x+y = c * (s.card : ℝ) := by
    rw [show x+y = c*((f 0 : ℝ)+(g 0 : ℝ)) by dsimp [x,y]; ring]
    congr 1
    exact_mod_cast hareaNat
  obtain ⟨hbnd,hstab⟩ := scalar hp hq hx hy hs hL hR ha hb
  rw [he,harea,mul_pow,hc] at hstab
  rw [he] at hbnd
  exact ⟨hbnd,hstab⟩

end HilbertQuarter.MeshScore
