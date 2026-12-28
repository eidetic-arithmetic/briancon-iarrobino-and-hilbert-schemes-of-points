import BandCut
import WeightLimit

/-!
# Adding specified vectors and functionals to a filtered action

Rank-one operators impose both kinds of records at once. Their initial
operators are matrix units in the prescribed rows and columns.
-/
noncomputable section
namespace HilbertQuarter.Pins
open Matrix Plucker Invariant

variable {I U K F : Type} [DecidableEq I] [Field K] [Field F]
  {H D : Finset I}

abbrev Axis (U : Type) (H D : Finset I) := U ⊕ (H × I) ⊕ (D × I)

def augment (A : U → Matrix I I K) (r : H → I → K) (f : D → I → K) :
    Axis U H D → Matrix I I K
  | .inl u => A u
  | .inr (.inl (g,l)) => Matrix.of fun i j => if j = l then r g i else 0
  | .inr (.inr (g,l)) => Matrix.of fun i j => if i = l then f g j else 0

def high (a : I → ℕ) (b : U → ℕ) : Axis U H D → ℕ
  | .inl u => b u
  | .inr (.inl (g,_)) => a g
  | .inr (.inr (_,l)) => a l

def low (a : I → ℕ) : Axis U H D → ℕ
  | .inl _ => 0
  | .inr (.inl (_,l)) => a l
  | .inr (.inr (g,_)) => a g

def units (K : Type) [Field K] (S : Finset I) (g : S) := (Pi.single (g : I) 1 : I → K)

structure Data (A : U → Matrix I I K) (a : I → ℕ) (b : U → ℕ)
    (r : H → I → K) (f : D → I → K) : Prop where
  inj : Function.Injective a
  homogeneous (u i j) : A u i j ≠ 0 → a i = a j + b u
  r_eq (g) : r g g = 1
  r_le (g i) : r g i ≠ 0 → a g ≤ a i
  f_eq (g) : f g g = 1
  f_le (g i) : f g i ≠ 0 → a i ≤ a g

variable {A : U → Matrix I I K} {a : I → ℕ} {b : U → ℕ}
   {r : H → I → K} {f : D → I → K}

theorem Data.filtered (h : Data A a b r f) :
    Filtered (augment A r f) a (high a b) (low a) := by
  rintro (u|⟨g,l⟩|⟨g,l⟩) i j hn
  · exact (h.homogeneous u i j hn).ge
  · by_cases he : j = l
    · subst j
      simp only [augment,of_apply,ite_true] at hn
      simp only [high,low]
      have := h.r_le _ _ hn
      omega
    · simp [augment,he] at hn
  · by_cases he : i = l
    · subst i
      simp only [augment,of_apply,ite_true] at hn
      simp only [high,low]
      have := h.f_le _ _ hn
      omega
    · simp [augment,he] at hn

theorem Data.limit (h : Data A a b r f) :
    initial (augment A r f) a (high a b) (low a) =
      augment A (units K H) (units K D) := by
  funext z
  ext i j
  rcases z with u|⟨g,l⟩|⟨g,l⟩
  · simp only [initial,of_apply,high,low,augment,Nat.add_zero]
    by_cases hn : A u i j = 0
    · simp [hn]
    · exact ite_eq_left (h.homogeneous u i j hn)
  · by_cases he : j = l
    · subst j
      by_cases hi : i = g
      · simp [initial,high,low,augment,hi,units,h.r_eq,add_comm]
      · have hne : a i + a l ≠ a l + a g := by
          have hni : a i ≠ a g := fun e => hi (h.inj e)
          omega
        simp [initial,high,low,augment,hne,units,hi]
    · simp [initial,augment,he]
  · by_cases he : i = l
    · subst i
      by_cases hj : j = g
      · simp [initial,high,low,augment,hj,units,h.f_eq,add_comm]
      · have hne : a l + a g ≠ a j + a l := by
          have hnj : a j ≠ a g := fun e => hj (h.inj e)
          omega
        simp [initial,high,low,augment,hne,units,hj]
    · simp [initial,augment,he]

variable [Fintype I]

theorem apply_high (g : H) (l : I) (v : I → K) :
    augment A r f (.inr (.inl (g,l))) *ᵥ v = v l • r g := by
  funext i
  simp [augment,mulVec,dotProduct,mul_comm]

theorem apply_low (g : D) (l : I) (v : I → K) :
    augment A r f (.inr (.inr (g,l))) *ᵥ v = Pi.single l (f g ⬝ᵥ v) := by
  funext i
  by_cases hi : i = l <;> simp [augment,mulVec,dotProduct,hi]

theorem kept {W : Submodule K (I → K)} (h : Kept A W)
    (hr : ∀ g, r g ∈ W) (hf : ∀ g v, v ∈ W → f g ⬝ᵥ v = 0) :
    Kept (augment A r f) W := by
  rintro (u|⟨g,l⟩|⟨g,l⟩) v hv
  · exact h u v hv
  · rw [apply_high]
    exact W.smul_mem _ (hr g)
  · rw [apply_low,hf g v hv]
    simp


omit [Fintype I] in
theorem extend_augment [Algebra K F] :
    extend (augment A r f) F =
      augment (extend A F) (fun g i => algebraMap K F (r g i))
        (fun g i => algebraMap K F (f g i)) := by
  funext u
  rcases u with u|⟨g,l⟩|⟨g,l⟩
  · rfl
  · ext; simp [Invariant.extend,augment,apply_ite (algebraMap K F)]
  · ext; simp [Invariant.extend,augment,apply_ite (algebraMap K F)]

omit [Fintype I] in
theorem units_extend (F : Type) [Field F] [Algebra K F] (S : Finset I) :
    (fun g i => algebraMap K F (units K S g i)) = units F S := by
  ext
  simp [units,Pi.single_apply,apply_ite (algebraMap K F)]

theorem force_high {W : Submodule K (I → K)}
    (h : Kept (augment A (units K H) (units K D)) W) (hn : W ≠ ⊥)
    (g : H) : Pi.single g.val 1 ∈ W := by
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he := h (.inr (.inl (g,i))) v hv
  rw [apply_high] at he
  exact (Submodule.smul_mem_iff W (show v i ≠ 0 from hi)).mp he

theorem force_low {W : Submodule K (I → K)}
    (h : Kept (augment A (units K H) (units K D)) W) (hn : W ≠ ⊤)
    (g : D) (v : I → K) (hv : v ∈ W) : v g = 0 := by
  by_contra he
  apply hn
  rw [Submodule.eq_top_iff']
  intro x
  apply Band.supported
  intro i _
  have hi := h (.inr (.inr (g,i))) v hv
  have hdot : units K D g ⬝ᵥ v = v g := by simp [units,dotProduct,Pi.single_apply]
  rw [apply_low,hdot] at hi
  apply (Submodule.smul_mem_iff W he).mp
  rw [← Pi.single_smul',smul_eq_mul,mul_one]
  exact hi


/-- A bound requiring only the forced coordinates of the special fiber. -/
theorem Data.reduce (h : Data A a b r f) (s : Finset I) {d : Cardinal}
    (force : ∀ (L : Type) [Field L] [Algebra K L] (Y : Submodule L (I → L)),
      Kept (Invariant.extend A L) Y → (∀ g : H, Pi.single g.val 1 ∈ Y) →
      (∀ (g : D) v, v ∈ Y → v g = 0) → Band.Forced s Y)
    (hb : Bound (Band.cut s A) d) : Bound (augment A r f) d := by
  apply filtered_bound h.filtered
  rw [h.limit]
  intro L _ _ Y hy
  rw [extend_augment,units_extend,units_extend] at hy
  by_cases h0 : Y = ⊥
  · subst Y
    rw [cost_zero Defined.bot]
    exact zero_le
  by_cases h1 : Y = ⊤
  · subst Y
    rw [cost_zero Defined.top]
    exact zero_le
  have hk : Kept (Invariant.extend A L) Y := fun u => hy (.inl u)
  have hf := force L Y hk (force_high hy h0) (force_low hy h1)
  exact (hf.cost_le K).trans (hb L _ (hf.kept hk))

end HilbertQuarter.Pins
