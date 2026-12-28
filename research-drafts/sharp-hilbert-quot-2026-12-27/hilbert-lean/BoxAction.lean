import FilteredPoint

/-!
# A rectangular monomial basis and companion shifts

At the edge of the box replace the next power by an arbitrary linear
combination of earlier powers on the same line. Reverse total degree
filters every such action with special fiber the nilpotent shifts.
-/
noncomputable section
namespace HilbertQuarter.Box
open Matrix Invariant
variable {K L U : Type} [Field K] [Field L] [Algebra K L]
    [Fintype U] [DecidableEq U] {e n : ℕ}

abbrev Idx (U : Type) (e n : ℕ) := Fin e × (U → Fin n)

def set (b : Idx U e n) (i : U) (k : Fin n) : Idx U e n :=
  (b.1,Function.update b.2 i k)

def column (c : U × Fin n → K) (i : U) (b : Idx U e n) : Idx U e n → K :=
  if h : (b.2 i).val + 1 < n then Pi.single (set b i ⟨_,h⟩) 1
  else ∑ k : Fin n, c (i,k) • Pi.single (set b i k) 1

def shift (e : ℕ) (c : U × Fin n → K) (i : U) : Matrix (Idx U e n) (Idx U e n) K :=
  Matrix.of fun a b => column c i b a

abbrev nil (K U : Type) [Field K] [Fintype U] [DecidableEq U] (e n : ℕ) :=
  shift e (0 : U × Fin n → K)

theorem step (c : U × Fin n → K) (i : U) (b : Idx U e n) :
    shift e c i *ᵥ Pi.single b 1 = column c i b :=
  mulVec_single_one _ _

omit [Algebra K L] in
theorem shift_map (f : K →+* L) (c : U × Fin n → K) (i : U) :
    (shift e c i).map f = shift e (f ∘ c) i := by
  ext a b
  by_cases h : (b.2 i).val + 1 < n
  · simp [shift,column,h,Pi.single_apply,apply_ite f]
  · simp [shift,column,h,Finset.sum_apply,Pi.single_apply,apply_ite f]

@[simp] theorem nil_extend (K L U : Type) [Field K] [Field L] [Algebra K L]
    [Fintype U] [DecidableEq U] (e n : ℕ) :
    extend (nil K U e n) L = nil L U e n := by
  funext i
  rw [extend,nil,shift_map]
  have h : algebraMap K L ∘ (0 : U × Fin n → K) = 0 := by ext; simp
  rw [h]

def reverseDegree (a : Idx U e n) := ∑ i, (n - (a.2 i).val)

theorem reverse_set (b : Idx U e n) (i : U) (k : Fin n) :
    reverseDegree (set b i k) + k.val = reverseDegree b + (b.2 i).val := by
  unfold reverseDegree
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => n - (b.2 j).val) (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, (n - ((set b i k).2 j).val) =
      ∑ j ∈ Finset.univ.erase i, (n - (b.2 j).val) :=
    Finset.sum_congr rfl fun j hj => by simp [set,(Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [set,Function.update_self]
  omega

theorem interior (c : U × Fin n → K) (i : U) (a b : Idx U e n)
    (h : (b.2 i).val + 1 < n) (ha : shift e c i a b ≠ 0) :
    reverseDegree a + 1 = reverseDegree b := by
  have e : a = set b i ⟨_,h⟩ := by
    by_contra he
    simp [shift,column,h,he] at ha
  subst a
  have hh := reverse_set b i ⟨_,h⟩
  change reverseDegree (set b i ⟨_,h⟩) + ((b.2 i).val + 1) = _ at hh
  omega

theorem edge (c : U × Fin n → K) (i : U) (a b : Idx U e n)
    (h : ¬ (b.2 i).val + 1 < n) (ha : shift e c i a b ≠ 0) :
    reverseDegree b ≤ reverseDegree a := by
  simp only [shift,column,h,dite_eq_right,not_false_eq_true,Matrix.of_apply,Finset.sum_apply] at ha
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have e : a = set b i k := by
    by_contra he
    simp [he] at hk
  subst a
  have hh := reverse_set b i k
  omega

theorem filtered (e : ℕ) (c : U × Fin n → K) :
    Filtered (shift e c) reverseDegree (fun _ => 0) (fun _ => 1) := by
  intro u i j h
  by_cases hj : (j.2 u).val + 1 < n
  · exact (interior c u i j hj h).ge
  · exact (edge c u i j hj h).trans (Nat.le_succ _)

theorem limit (e : ℕ) (c : U × Fin n → K) :
    initial (shift e c) reverseDegree (fun _ => 0) (fun _ => 1) = nil K U e n := by
  funext i
  ext a b
  simp only [initial,Matrix.of_apply,Nat.add_zero]
  by_cases h : (b.2 i).val + 1 < n
  · have eq : shift e c i a b = nil K U e n i a b := by simp [nil,shift,column,h]
    by_cases ha : shift e c i a b = 0
    · rw [← eq,ha,ite_self]
    rw [ite_eq_left (interior c i a b h ha),eq]
  · have eq : nil K U e n i a b = 0 := by simp [nil,shift,column,h]
    rw [eq]
    split
    · by_contra hn
      have := edge c i a b h hn
      omega
    · rfl

end HilbertQuarter.Box
