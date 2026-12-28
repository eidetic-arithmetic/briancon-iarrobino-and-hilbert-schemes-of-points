import BoxAction
import CoordinateChart

/-!
# The nilpotent box

The pure shifts commute, the constant generators reach every basis
vector, and any sufficiently long word vanishes.
-/
noncomputable section
namespace HilbertQuarter.Box
open Matrix Module ChartPoints
variable {U F : Type} [Fintype U] [DecidableEq U] [Field F] {e n : ℕ}

def degree (b : Idx U e n) := ∑ i, (b.2 i).val

theorem degree_set (b : Idx U e n) (i : U) (k : Fin n) :
    degree (set b i k) + (b.2 i).val = degree b + k.val := by
  unfold degree
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (b.2 j).val) (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, ((set b i k).2 j).val =
      ∑ j ∈ Finset.univ.erase i, (b.2 j).val :=
    Finset.sum_congr rfl fun j hj => by simp [set,(Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [set,Function.update_self]
  omega

theorem degree_step (b : Idx U e n) (i : U) (h : (b.2 i).val + 1 < n) :
    degree (set b i ⟨_,h⟩) = degree b + 1 := by
  have he := degree_set b i ⟨_,h⟩
  change _ = degree b + ((b.2 i).val + 1) at he
  omega

omit [DecidableEq U] in
theorem degree_bound (b : Idx U e n) : degree b ≤ Fintype.card U * n := by
  exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => n)
    fun i _ => (b.2 i).isLt.le).trans (by simp)

theorem reach [NeZero n] {P : Idx U e n → Prop} (base : ∀ j, P (j,0))
    (hs : ∀ b i (h : (b.2 i).val + 1 < n), P b → P (set b i ⟨_,h⟩))
    (a : Idx U e n) : P a := by
  induction ha : degree a using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases h : ∀ i, a.2 i = 0
    · have he : a = (a.1,0) := Prod.ext rfl (funext h)
      exact he.symm ▸ base a.1
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hn : (a.2 i).val ≠ 0 := fun h => hi (Fin.ext h)
    let b := set a i ⟨(a.2 i).val - 1,by omega⟩
    have hbi : (b.2 i).val = (a.2 i).val - 1 := by simp [b,set]
    have hp : (b.2 i).val + 1 < n := by omega
    have e : set b i ⟨_,hp⟩ = a := by
      have hval : (⟨_,hp⟩ : Fin n) = a.2 i := Fin.ext (by change (b.2 i).val + 1 = _; omega)
      rw [hval]
      simp [b,set]
    have hdeg := degree_step b i hp
    rw [e] at hdeg
    exact e ▸ hs b i hp (ih (degree b) (by omega) b rfl)

abbrev action (F U : Type) [Field F] [Fintype U] [DecidableEq U] (e n : ℕ) (i : U) :=
  (nil F U e n i).mulVecLin

theorem move (i : U) (b : Idx U e n) :
    action F U e n i (Pi.single b 1) =
      if h : (b.2 i).val + 1 < n then Pi.single (set b i ⟨_,h⟩) 1 else 0 := by
  rw [action,mulVecLin_apply,nil,step]
  simp [column]

theorem commute (i j : U) : Commute (action F U e n i) (action F U e n j) := by
  by_cases h : i = j
  · rw [h]
  apply (Pi.basisFun F (Idx U e n)).ext
  intro b
  rw [mul_apply_eq_comp,mul_apply_eq_comp,Pi.basisFun_apply,move,move]
  by_cases hi : (b.2 i).val + 1 < n <;> by_cases hj : (b.2 j).val + 1 < n <;>
    simp only [hi,hj,move,map_zero,dite_eq_left,dite_eq_right,not_false_eq_true] <;>
    simp [set,hi,hj,h,Ne.symm h,Function.update_comm h]

theorem endWord [NeZero n] (j : Fin e) (w : List U) (hw : Fintype.card U * n < w.length) :
    applyWord (action F U e n) (Pi.single (j,0) 1) w = 0 := by
  have h (z : List U) :
      applyWord (action F U e n) (Pi.single (j,0) 1) z = 0 ∨
      ∃ b, degree b = z.length ∧ applyWord (action F U e n) (Pi.single (j,0) 1) z =
        Pi.single b 1 := by
    induction z with
    | nil => exact Or.inr ⟨(j,0),by simp [degree],rfl⟩
    | cons i z ih =>
      rw [applyWord]
      rcases ih with he | ⟨b,hb,he⟩
      · exact Or.inl (by rw [he,map_zero])
      rw [he,move]
      split
      · rename_i hi
        exact Or.inr ⟨_,(degree_step b i hi).trans (by rw [hb,List.length_cons]),rfl⟩
      · exact Or.inl rfl
  rcases h w with he | ⟨b,hb,_⟩
  · exact he
  · exact False.elim (hw.not_ge (hb ▸ degree_bound b))

end HilbertQuarter.Box
