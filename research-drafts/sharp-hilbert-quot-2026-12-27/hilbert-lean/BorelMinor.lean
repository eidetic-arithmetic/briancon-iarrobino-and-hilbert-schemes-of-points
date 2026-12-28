import Echelon

/-!
# Minimum-weight pivots are invariant under triangular contractions

The family A(t) may be specified just on an infinite subfield. Its
conjugation by diag(t^a) is A(1). Smaller minors vanish in a polynomial
family of column frames also at zero. No smoothness is needed.
-/
noncomputable section
namespace HilbertQuarter.Echelon
open Plucker Matrix Polynomial
open scoped Polynomial Classical
variable {F K I J : Type} [Field F] [Field K] [Algebra K F] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem triangular {M : Matrix J J F} {v : J → ℕ} (hv : Function.Injective v)
    (hd : ∀ j, M j j ≠ 0) (ht : ∀ i j, M i j ≠ 0 → v i ≤ v j) :
    Function.Injective M.mulVec := by
  change Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  by_contra ne
  let s := Finset.univ.filter fun i => x i ≠ 0
  have hn : s.Nonempty := by
    by_contra he
    exact ne (funext fun i => by
      by_contra hi
      exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  obtain ⟨i,hi,hm⟩ := s.exists_max_image v hn
  have he := congrFun hx i
  rw [mulVecLin_apply,mulVec,dotProduct,Finset.sum_eq_single i] at he
  · exact mul_ne_zero (hd i) (Finset.mem_filter.mp hi).2 he
  · intro j hj ne
    by_contra h
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
    exact ne (hv ((hm j (Finset.mem_filter.mpr ⟨hj,hb⟩)).antisymm (ht i j ha)))
  · simp

def blow (a : I → ℕ) (p : J → I) (M : Matrix I J F) :=
  Matrix.of fun i j => C (M i j) * X ^ (a i - a (p j))

variable {a : I → ℕ} {p : J → I} {M : Matrix I J F}
variable {P : Submodule F (I → F) → Prop}

omit [Fintype J] in
theorem Ordered.limit (h : Ordered a p M) (ha : Function.Injective a) (i : I) (j : J) :
    (blow a p M i j).eval 0 = if i = p j then 1 else 0 := by
  by_cases he : i = p j
  · simp [he,blow,h.diag]
  by_cases hz : M i j = 0
  · simp [blow,he,hz]
  have hn : a i - a (p j) ≠ 0 := Nat.sub_ne_zero_of_lt
    (lt_of_le_of_ne (h.later i j hz) fun e => he (ha e.symm))
  simp [he,blow,zero_pow hn]

variable [Fintype I] {A : K → Matrix I I F}

def Contracts (a : I → ℕ) (A : K → Matrix I I F) := ∀ (t : K) i j,
  algebraMap K F t ^ a i * A t i j = A 1 i j * algebraMap K F t ^ a j

theorem scale_rows (h : Ordered a p M) (hc : Contracts a A) (q : J → I) (t : K) :
    rows q (A 1 * (blow a p M).map (evalRingHom (algebraMap K F t))) *
      diagonal (fun j => algebraMap K F t ^ a (p j)) =
      diagonal (fun j => algebraMap K F t ^ a (q j)) * rows q (A t * M) := by
  ext i j
  rw [mul_diagonal,diagonal_mul]
  simp only [rows,submatrix_apply,id_eq,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,
    Matrix.map_apply,blow,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  change A 1 (q i) k * (C (M k j) * X ^ (a k - a (p j))).eval _ * _ = _
  rw [eval_mul,eval_C,eval_pow,eval_X,← mul_assoc (algebraMap K F t ^ a (q i)),hc]
  by_cases hz : M k j = 0
  · simp [hz]
  rw [mul_assoc (A 1 _ _),mul_assoc (M k j),← pow_add,Nat.sub_add_cancel (h.later k j hz)]
  ac_rfl

def movingMinor (M : Matrix I J F) (p q : J → I) (a : I → ℕ) (S : Matrix I I F) :=
  minor (S.map C * blow a p M) q

theorem moving_eval (q : J → I) (S : Matrix I I F) (z : F) :
    (movingMinor M p q a S).eval z =
      minor (S * (blow a p M).map (evalRingHom z)) q := by
  change evalRingHom z (rows q (S.map C * blow a p M)).det = _
  rw [RingHom.map_det]
  change ((rows q (S.map C * blow a p M)).map (evalRingHom z)).det = _
  have he : (S.map C).map (evalRingHom z) = S := by
    ext i j
    exact eval_C
  rw [rows_map,Matrix.map_mul,he]
  rfl

theorem Best.smaller [Infinite K] (h : Best P a p M) (hc : Contracts a A)
    (hp : ∀ t, P (space (A t * M))) {q : J → I} (hq : score a q < score a p) :
    (movingMinor M p q a (A 1)).eval 0 = 0 := by
  let f := movingMinor M p q a (A 1)
  have hz : X * f = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (algebraMap K F).injective).mono
    rintro _ ⟨t,rfl⟩
    change (X * f).eval _ = 0
    rw [eval_mul,eval_X]
    by_cases ht : algebraMap K F t = 0
    · simp [ht]
    apply mul_eq_zero_of_right
    unfold f
    rw [moving_eval]
    have he := congrArg Matrix.det (scale_rows h.ordered hc q t)
    rw [det_mul,det_mul,det_diagonal] at he
    have hm : minor (A t * M) q = 0 := by
      by_contra hn
      exact hq.not_ge (h.least _ _ (hp t) hn)
    unfold minor at hm
    rw [hm,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (Finset.prod_ne_zero_iff.mpr
      fun _ _ => pow_ne_zero _ ht)
  have he := (mul_eq_zero.mp hz).resolve_left X_ne_zero
  change f.eval 0 = 0
  rw [he,eval_zero]


theorem Best.borel [Infinite K] (h : Best P a p M) (ha : Function.Injective a)
    (hc : Contracts a A) (hp : ∀ t, P (space (A t * M)))
    (hd : ∀ i, A 1 i i ≠ 0) (ht : ∀ i j, A 1 i j ≠ 0 → a i ≤ a j)
    {l : I} {k : J} (hl : A 1 l (p k) ≠ 0) : l ∈ Set.range p := by
  by_contra hn
  let s := Finset.univ.filter fun j => A 1 l (p j) ≠ 0
  have hs : s.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  obtain ⟨j,hj,hm⟩ := s.exists_min_image (a ∘ p) hs
  have hx := (Finset.mem_filter.mp hj).2
  have hlt : a l < a (p j) := lt_of_le_of_ne (ht _ _ hx)
    fun e => hn ⟨j,(ha e).symm⟩
  let q := Function.update p j l
  have hz := h.smaller hc hp (score_lt j l hlt)
  rw [moving_eval] at hz
  let Y := rows q (A 1 * (blow a p M).map (evalRingHom 0))
  have hY (x y : J) : Y x y = A 1 (q x) (p y) := by
    change (A 1 * (blow a p M).map (evalRingHom 0)) (q x) y = _
    have he (i : I) : (blow a p M i y).eval 0 = if i = p y then 1 else 0 :=
      h.ordered.limit ha i y
    simp [Matrix.mul_apply,he]
  have hi : Function.Injective Y.mulVec := by
    apply triangular (ha.comp h.ordered.injective)
    · intro x
      by_cases he : x = j
      · simpa [he,hY,q] using hx
      · simpa [hY,q,he] using hd (p x)
    · intro x y hy
      rw [hY] at hy
      by_cases he : x = j
      · subst x
        simp only [q,Function.update_self] at hy
        exact hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
      · simp only [q,Function.update_of_ne he] at hy
        exact ht _ _ hy
  exact ((Matrix.isUnit_iff_isUnit_det Y).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero hz

end HilbertQuarter.Echelon
