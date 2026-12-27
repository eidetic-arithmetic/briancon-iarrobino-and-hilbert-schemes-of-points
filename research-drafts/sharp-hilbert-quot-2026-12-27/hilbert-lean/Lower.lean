import Std
namespace HilbertQuarter.Lower

/-- Exact expression for the dimension of the half-layer Grassmannian in
the hyperplane excluding one pure power. -/
def grass (b : Nat) := (b/2)*(b-1-b/2)

theorem floor_bound (b : Nat) : (b-2)^2 ≤ 4*grass b ∧ 4*grass b ≤ b^2 := by
  unfold grass
  have h1 := Nat.mul_le_mul (show b-2 ≤ 2*(b/2) by omega)
    (show b-2 ≤ 2*(b-1-b/2) by omega)
  have h2 := Nat.mul_le_mul (show 2*(b/2) ≤ b by omega)
    (show 2*(b-1-b/2) ≤ b by omega)
  rw [Nat.pow_two,Nat.pow_two]
  have h : 4*(b/2*(b-1-b/2)) = 2*(b/2)*(2*(b-1-b/2)) := by grind
  rw [h]
  exact ⟨h1,h2⟩

/-- Cleared lower estimate at ambient dimension r=m+1. F denotes r!,
G denotes m!, J bounds the outer radius, and I bounds from below the
effective radius after reserving the pure power and rounding the half layer.
The scale inequality k*J ≤ (k+1)*I gives a multiplicative error tending to one.
No assumption on the number of positions is required. -/
theorem lower (m F G k e n J I b dim : Nat)
    (outer : F*n ≤ e*J^(m+1)) (inner : e*I^m ≤ G*(b-2))
    (ratio : k*J ≤ (k+1)*I) (family : grass b ≤ dim) :
    e^2*(F*n)^(2*m)*k^(2*m*(m+1)) ≤
      (4*G^2*dim)^(m+1)*(k+1)^(2*m*(m+1)) := by
  have a := Nat.pow_le_pow_left outer (2*m)
  have h := Nat.le_trans (floor_bound b).1 (Nat.mul_le_mul_left 4 family)
  have hi := Nat.pow_le_pow_left inner 2
  rw [Nat.mul_pow, Nat.mul_pow G] at hi
  have u : e^2*(I^m)^2 ≤ 4*G^2*dim := by
    apply Nat.le_trans hi
    apply Nat.le_trans (Nat.mul_le_mul_left (G^2) h)
    exact Nat.le_of_eq (by ac_rfl)
  have v := Nat.pow_le_pow_left u (m+1)
  have z := Nat.pow_le_pow_left ratio (2*m*(m+1))
  rw [Nat.mul_pow, Nat.mul_pow (k+1)] at z
  rw [Nat.mul_pow e, ← Nat.pow_mul, Nat.mul_comm (m+1) (2*m)] at a
  rw [Nat.mul_pow, ← Nat.pow_mul e, ← Nat.pow_mul I, ← Nat.pow_mul I,
    Nat.mul_comm m 2, show 2*(m+1) = 2+2*m by omega,Nat.pow_add e] at v
  have p := Nat.mul_le_mul_right (k^(2*m*(m+1))) (Nat.mul_le_mul_left (e^2) a)
  have q := Nat.mul_le_mul_left (e^2*e^(2*m)) z
  have s := Nat.mul_le_mul_right ((k+1)^(2*m*(m+1))) v
  grind

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

/-- Number of degree d monomials in m+1 variables by separating off
those divisible by the last variable. -/
def layer : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | m+1,d+1 => layer m (d+1) + layer (m+1) d

def rising : Nat → Nat → Nat
  | _,0 => 1
  | j,m+1 => (j+m)*rising j m

theorem rising_left (j m : Nat) : rising j (m+1) = j*rising (j+1) m := by
  induction m with
  | zero => simp [rising]
  | succ m ih =>
    rw [rising, ih, rising.eq_2 (j+1) m]
    grind

theorem count (m d : Nat) : fac m * layer m d = rising (d+1) m := by
  induction m generalizing d with
  | zero => simp [fac,layer,rising]
  | succ m ih =>
    induction d with
    | zero =>
      rw [layer,Nat.mul_one,fac,rising,← ih 0,show layer m 0 = 1 by cases m <;> simp [layer],Nat.mul_one]
      grind
    | succ d hd =>
      rw [layer,Nat.mul_add,hd,fac,Nat.mul_assoc, ih (d+1),rising_left (d+1) m,
        rising.eq_2 (d+1+1) m]
      grind

theorem bounds (j m : Nat) : j^m ≤ rising j m ∧ rising j m ≤ (j+m)^m := by
  induction m with
  | zero => simp [rising]
  | succ m ih =>
    rw [rising, Nat.pow_succ,Nat.pow_succ (j+m.succ)]
    constructor
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) ih.1
    · rw [Nat.mul_comm ((j+m.succ)^m)]
      exact Nat.mul_le_mul (by omega) (Nat.le_trans ih.2 (Nat.pow_le_pow_left (by omega) m))

theorem layer_margin (m j e : Nat) (hm : 2 ≤ m) (he : 0 < e)
    (hj : 2 * fac m ≤ j) (hj' : 1 ≤ j) :
    e*(j-1)^m ≤ fac m * (e*layer m (j-1)-2) := by
  have z : (j-1)^m + j ≤ j^m := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hm
    have hm' : m = (t+1)+1 := by omega
    rw [hm',Nat.pow_succ, Nat.pow_succ j]
    have a := Nat.mul_le_mul_right (j-1) (Nat.pow_le_pow_left (show j-1 ≤ j by omega) (t+1))
    have b := Nat.le_self_pow (n := t+1) (by omega) j
    have c : j^(t+1)*j = j^(t+1)*(j-1)+j^(t+1) := by
      rw [← Nat.mul_succ, show (j-1).succ = j by omega]
    omega
  have h := (bounds j m).1
  have a := count m (j-1)
  rw [Nat.sub_add_cancel hj'] at a
  have b := Nat.mul_le_mul_left e (Nat.le_trans z h)
  rw [Nat.mul_add,← a] at b
  have c := Nat.mul_le_mul_right j he
  rw [Nat.mul_sub, Nat.mul_left_comm (fac m) e]
  omega

/-- At the largest admissible layer, the next midpoint exceeds n, so in
particular n is at most e times the full length through degree j. -/
theorem half_layer (m j e n k dim : Nat) (hm : 2 ≤ m) (he : 0 < e)
    (hj : 2*fac m ≤ j) (large : k*(m+3)+1 ≤ j)
    (next : n ≤ e*layer (m+1) j)
    (family : grass (e*layer m (j-1)) ≤ dim) :
    e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
      (4*(fac m)^2*dim)^(m+1)*(k+1)^(2*m*(m+1)) := by
  have ho := Nat.mul_le_mul_left (fac (m+1)) next
  rw [Nat.mul_left_comm, count] at ho
  have h := Nat.le_trans ho (Nat.mul_le_mul_left e (bounds (j+1) (m+1)).2)
  apply lower m _ _ _ _ _ (j+1+(m+1)) (j-1) _ _ h
    (layer_margin m j e hm he hj (by omega)) _ family
  have eq : j-1+1 = j := by omega
  have factor : k*(j-1)+k = k*j := by rw [← Nat.mul_succ, show (j-1).succ = j by omega]
  simp only [Nat.mul_add, Nat.add_mul,Nat.mul_one,Nat.one_mul] at large ⊢
  omega

def midpoint (m e j : Nat) := e*layer (m+1) (j-1) - (e*layer m (j-1))/2

theorem positive (m d : Nat) : 1 ≤ layer m d := by
  induction m generalizing d with
  | zero => simp [layer]
  | succ m ih =>
    cases d with
    | zero => simp [layer]
    | succ d => rw [layer]; exact Nat.le_trans (ih _) (Nat.le_add_right _ _)

theorem grows (m d : Nat) : d+1 ≤ layer (m+1) d ∧ layer m d ≤ layer (m+1) d := by
  induction d with
  | zero => cases m <;> simp [layer]
  | succ d ih =>
    rw [layer.eq_3 m d]
    have := positive m (d+1)
    omega

theorem last (m e n j : Nat) (he : 0 < e) (hj : 0 < j)
    (start : midpoint m e j ≤ n) :
    ∃ i, j ≤ i ∧ midpoint m e i ≤ n ∧ n < midpoint m e (i+1) := by
  have bound (i : Nat) (hi : 0 < i) (h : midpoint m e i ≤ n) : i ≤ 2*n := by
    have a := grows m (i-1)
    have b := Nat.mul_le_mul_left e a.2
    have c := Nat.mul_le_mul_right (layer (m+1) (i-1)) he
    unfold midpoint at h
    omega
  suffices ∀ fuel i, 0 < i → 2*n < i+fuel → midpoint m e i ≤ n →
      ∃ u, i ≤ u ∧ midpoint m e u ≤ n ∧ n < midpoint m e (u+1) from
    this (2*n+1) j hj (by omega) start
  intro fuel
  induction fuel with
  | zero =>
    intro i hi hf h
    have := bound i hi h
    omega
  | succ f ih =>
    intro i hi hf h
    by_cases h' : midpoint m e (i+1) ≤ n
    · obtain ⟨u,hu,x,y⟩ := ih (i+1) (by omega) (by omega) h'
      exact ⟨u,by omega,x,y⟩
    · exact ⟨i,by omega,h,by omega⟩

theorem uniform_lower (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    ∃ C, ∀ e n dim : Nat, 0 < e → C*e ≤ n →
    (∀ j, 1 ≤ j → midpoint m e j ≤ n → grass (e*layer m (j-1)) ≤ dim) →
    e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
      (4*(fac m)^2*dim)^(m+1)*(k+1)^(2*m*(m+1)) := by
  let j := 2*fac m + k*(m+3)+1
  refine ⟨layer (m+1) (j-1),?_⟩
  intro e n dim he hn family
  rw [Nat.mul_comm] at hn
  have hs : midpoint m e j ≤ n := Nat.le_trans (Nat.sub_le _ _) hn
  obtain ⟨i,hi,h0,h1⟩ := last m e n j he (by unfold j; omega) hs
  unfold midpoint at h1
  rw [Nat.add_sub_cancel] at h1
  unfold j at hi
  exact half_layer m i e n k dim hm he (by omega) (by omega) (by omega)
    (family i (by omega) h0)
end HilbertQuarter.Lower
