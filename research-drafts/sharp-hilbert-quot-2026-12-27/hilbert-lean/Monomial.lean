import GeometricLower

namespace HilbertQuarter.Monomial
open Lower Jets Standard GeometricLower

inductive Mon : Nat → Type where
| last : Nat → Mon 0
| cons {m : Nat} : Nat → Mon m → Mon (m+1)

def deg : {m : Nat} → Mon m → Nat
| _, .last n => n
| _, .cons a x => a + deg x

def code : {m : Nat} → Mon m → Nat
| _, .last _ => 0
| _, .cons 0 x => code x
| m+1, .cons (a+1) x => layer m (a+1+deg x) + code (.cons a x)
termination_by m x => (m,deg x)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · apply Prod.Lex.right; simp [deg]

def decode : (m d : Nat) → Nat → Mon m
| 0,d,_ => .last d
| m+1,0,_ => .cons 0 (decode m 0 0)
| m+1,d+1,i =>
  if i < layer m (d+1) then .cons 0 (decode m (d+1) i)
  else match decode (m+1) d (i-layer m (d+1)) with
    | .cons a x => .cons (a+1) x

theorem rank {m} (x : Mon m) :
    code x < layer m (deg x) ∧ decode m (deg x) (code x) = x := by
  match m,x with
  | 0,.last n => simp [code,deg,layer,decode]
  | m+1,.cons 0 x =>
    have h := rank x
    simp only [code,deg,Nat.zero_add]
    cases hd : deg x with
    | zero =>
      rw [hd] at h
      have hx : layer m 0 = 1 := by cases m <;> simp [layer]
      have hz : code x = 0 := by omega
      rw [hz] at h
      simp [decode,h.2,layer,hz]
    | succ d =>
      rw [hd] at h
      rw [decode,ite_eq_left h.1,h.2,layer.eq_3]
      exact ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _),rfl⟩
  | m+1,.cons (a+1) x =>
    obtain ⟨hl,hr⟩ := rank (.cons a x)
    rw [deg] at hl hr
    rw [code,deg,show a+1+deg x = a+deg x+1 by omega,layer.eq_3,decode,
      ite_eq_right (by omega),Nat.add_sub_cancel_left,hr]
    simp
    omega
termination_by (m,deg x)
decreasing_by all_goals simp_wf <;> simp [deg] <;> omega

theorem unrank (m d i : Nat) (h : i < layer m d) :
    deg (decode m d i) = d ∧ code (decode m d i) = i := by
  induction m generalizing d i with
  | zero =>
    rw [layer] at h
    simp [deg,code,decode]; omega
  | succ m ih =>
    induction d generalizing i with
    | zero =>
      rw [layer] at h
      have ht := ih 0 0 (positive _ _)
      simp [decode,code,deg,ht]; omega
    | succ d hd =>
      rw [layer.eq_3] at h
      rw [decode]
      split
      next hi =>
        have ht := ih _ _ hi
        simp [code,deg,ht]
      next hi =>
        have ht := hd (i-layer m (d+1)) (by omega)
        cases he : decode (m+1) d (i-layer m (d+1)) with
        | cons a x =>
          rw [he,deg] at ht
          simp only [deg,code]
          rw [show a+1+deg x = d+1 by omega]
          omega

inductive Var : Nat → Type where
| last : Var 0
| first {m : Nat} : Var (m+1)
| rest {m : Nat} : Var m → Var (m+1)

def step : {m : Nat} → Var m → Mon m → Mon m
| _,.last,.last n => .last (n+1)
| _,.first,.cons a x => .cons (a+1) x
| _,.rest i,.cons a x => .cons a (step i x)

theorem rise {m} (i : Var m) (x : Mon m) : deg (step i x) = deg x + 1 := by
  induction i with
  | last => cases x; rfl
  | first => cases x; simp [step,deg]; omega
  | rest i h => cases x; simp [step,deg,h,Nat.add_assoc]

theorem commute {m} (i j : Var m) (x : Mon m) :
    step i (step j x) = step j (step i x) := by
  induction i with
  | last => cases j; rfl
  | first => cases j <;> cases x <;> rfl
  | rest i h => cases j <;> cases x <;> simp [step,h]

theorem nonpure {m} (i : Var m) (x : Mon m) (h : code x ≠ 0) :
    code (step i x) ≠ 0 := by
  induction i with
  | last => cases x; simp [code] at h
  | @first m =>
    cases x with
    | cons a y =>
      rw [step,code]
      have := positive m (a+1+deg y)
      omega
  | @rest m i ih =>
    cases x with
    | cons a y =>
      cases a with
      | zero => rw [step,code]; exact ih y (by rwa [code] at h)
      | succ a =>
        rw [step,code]
        have := positive m (a+1+deg (step i y))
        omega

abbrev Term (m e : Nat) := Mon m × Fin e

def grading (m e : Nat) (he : 0 < e) : Grading (Term m e) (Var m) m e where
  step i x := (step i x.1,x.2)
  deg x := deg x.1
  idx x := e*code x.1 + x.2.val
  term d j := (decode m d (j/e),⟨j%e,Nat.mod_lt _ he⟩)
  degree d j hj := (unrank m d (j/e)
    ((Nat.div_lt_iff_lt_mul he).mpr (by rwa [Nat.mul_comm]))).1
  index d j hj := by
    have h := (unrank m d (j/e)
      ((Nat.div_lt_iff_lt_mul he).mpr (by rwa [Nat.mul_comm]))).2
    change e*code (decode m d (j/e))+j%e = j
    rw [h,Nat.div_add_mod]
  rise i x := rise i x.1
  nonpure i x h := by
    change e*code (step i x.1) + x.2.val ≠ 0
    change e*code x.1 + x.2.val ≠ 0 at h
    by_cases hc : code x.1 = 0
    · rw [hc,Nat.mul_zero] at h; omega
    have := Nat.mul_pos he (Nat.pos_of_ne_zero (nonpure i x.1 hc))
    omega

theorem complete (m e : Nat) (he : 0 < e) : Complete (grading m e he) where
  size x := by
    have hc := Nat.mul_le_mul_left e (rank x.1).1
    rw [Nat.mul_succ] at hc
    change e*code x.1 + x.2.val < e*layer m (deg x.1)
    omega
  back x := by
    have hd : (e*code x.1+x.2.val)/e = code x.1 := by
      rw [Nat.mul_add_div he, Nat.div_eq_of_lt x.2.isLt, Nat.add_zero]
    have hm : (e*code x.1+x.2.val)%e = x.2.val := by
      have h := Nat.div_add_mod (e*code x.1+x.2.val) e
      rw [hd] at h; omega
    apply Prod.ext
    · change decode m (deg x.1) ((e*code x.1+x.2.val)/e) = x.1
      rw [hd,(rank x.1).2]
    · exact Fin.ext hm

theorem punctual_chains {K : Type} [Lean.Grind.Field K] (u : Nat → K)
    (hu : Function.Injective u) (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    ∃ C, ∀ e n, ∀ he : 0 < e, C*e ≤ n →
      ∃ dim, witness K (grading m e he) n dim ∧
      e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
        (4*(fac m)^2*dim)^(m+1)*(k+1)^(2*m*(m+1)) := by
  let j := 2*fac m+k*(m+3)+1
  refine ⟨layer (m+1) (j-1),?_⟩
  intro e n he hn
  rw [Nat.mul_comm] at hn
  have hs : midpoint m e j ≤ n := Nat.le_trans (Nat.sub_le _ _) hn
  obtain ⟨i,hi,h0,h1⟩ := last m e n j he (by unfold j; omega) hs
  unfold midpoint at h1
  rw [Nat.add_sub_cancel] at h1
  unfold j at hi
  exact ⟨_,construct _ (complete m e he) u hu he n i (by omega) h0,
    half_layer m i e n k _ hm he (by omega) (by omega) (by omega) (Nat.le_refl _)⟩
end HilbertQuarter.Monomial
