import MeshSmall

/-!
# Dyadic exterior cells and the central rectangle
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Box
open scoped Classical
variable {U : Type} [Fintype U] [DecidableEq U] {e n : ℕ}

def trim (b T j : ℕ) : ℕ := if j < b-T then 0 else if j < b+T then 1 else 2

theorem trim_mono (b T : ℕ) : Monotone (trim b T) := by
  intro i j h
  unfold trim
  split_ifs <;> omega

theorem trim_one {b T j : ℕ} : trim b T j = 1 ↔ b-T ≤ j ∧ j < b+T := by
  unfold trim
  split_ifs
  · simp
    omega
  · simp_all
  · simp_all

theorem trim_displacement {b T j : ℕ} (h : trim b T j ≠ 1) : T ≤ displacement b j := by
  unfold displacement
  have hh : ¬(b-T ≤ j ∧ j < b+T) := fun H => h (trim_one.mpr H)
  omega

def level (x : Idx U e n) (i : U) : Fin (n+1) :=
  ⟨dyadic (exponents x i), (Nat.log_le_self _ _).trans_lt
    (Nat.succ_lt_succ (x.2 i).isLt)⟩

omit [Fintype U] [DecidableEq U] in
theorem level_mono {x y : Idx U e n} (h : Below x y) (i : U) :
    (level x i).val ≤ (level y i).val := by
  change Nat.log 2 (_+1) ≤ Nat.log 2 (_+1)
  exact Nat.log_mono_right (Nat.add_le_add_right (h.2 i) 1)

def central (b T : ℕ) (x : Idx U e n) : Prop :=
  ∀ i, trim b T (level x i).val = 1

omit [Fintype U] [DecidableEq U] in
theorem central_coord {b T : ℕ} {x : Idx U e n} (h : central b T x) (i : U) :
    2^(b-T)-1 ≤ exponents x i ∧ exponents x i < 2^(b+T)-1 := by
  obtain ⟨h1,h2⟩ := trim_one.mp (h i)
  change b-T ≤ dyadic (exponents x i) at h1
  change dyadic (exponents x i) < b+T at h2
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) h1
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h2)
  have h5 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (exponents x i+1)
  have h6 := (dyadic_mem (exponents x i)).1
  unfold dyadicWidth at h6
  refine ⟨(Nat.sub_le_sub_right h3 1).trans h6,?_⟩
  have h7 : exponents x i+1 < 2^(dyadic (exponents x i)).succ := h5
  omega


variable {s : Finset (Idx U e n)} {J : Type}

def inside (s : Finset (Idx U e n)) (b T : ℕ) := s.filter (central b T)

def inner {b T : ℕ} (x : s) (h : central b T x.val) : inside s b T :=
  ⟨x.val,mem_filter.mpr ⟨x.property,h⟩⟩

def withExterior (j : Fin e) (hs : ∀ x ∈ s, x.1 = j) (b T : ℕ)
    (P : Cells J (inside s b T)) : Cells (J ⊕ (U → Fin (n+1))) s := by
  let C := (oneCell s j hs).byCoordinates (fun i x => trim b T (level x.val i).val)
    (fun i {_ _} h _ => trim_mono b T (level_mono h i))
  let label (x : s) : J ⊕ (U → Fin (n+1)) :=
    if h : central b T x.val then .inl (P.owner (inner x h)) else .inr (level x.val)
  let v (x : s) : ℕ :=
    if h : central b T x.val then P.potential (inner x h) else ∑ i, (level x.val i).val
  have hm {x y : s} (h : C.owner x = C.owner y) :
      central b T x.val ↔ central b T y.val := by
    have hh := congrArg Prod.snd h
    change (fun i => trim b T (level x.val i).val) =
      (fun i => trim b T (level y.val i).val) at hh
    change (∀ i, (fun i => trim b T (level x.val i).val) i = 1) ↔ _
    exact Iff.of_eq (congrArg (fun a : U → ℕ => ∀ i, a i = 1) hh)
  let R := C.refineBy label v
    (fun {x y} h he => by
      have hh := hm he
      by_cases hx : central b T x.val
      · have hy := hh.mp hx
        simpa only [v,dite_eq_left hx,dite_eq_left hy] using P.mono h
      · have hy := fun t => hx (hh.mpr t)
        simp only [v,dite_eq_right hx,dite_eq_right hy]
        exact sum_le_sum fun i _ => level_mono h i)
    (fun {x y} h he => by
      have hh := hm he
      by_cases hx : central b T x.val
      · have hy := hh.mp hx
        simp only [label,v,dite_eq_left hx,dite_eq_left hy,Sum.inl.injEq]
        exact P.same h
      · have hy := fun t => hx (hh.mpr t)
        simp only [label,v,dite_eq_right hx,dite_eq_right hy,Sum.inr.injEq]
        exact ⟨fun H => funext fun i => Fin.ext
          ((sum_eq_sum_iff_of_le (s := univ) (fun i _ => level_mono h i)).mp H i (mem_univ i)),
          fun H => by rw [H]⟩)
  refine ⟨label,R.potential,fun {x y} _ => (hs _ x.property).trans (hs _ y.property).symm,R.mono,?_⟩
  intro x y h
  refine (R.same h).trans ⟨fun H => congrArg Prod.snd H,?_⟩
  intro H
  have he : C.owner x = C.owner y := by
    unfold label at H
    split at H <;> split at H
    · rename_i hx hy
      have hf : (fun i => trim b T (level x.val i).val) =
          fun i => trim b T (level y.val i).val :=
        funext fun i => (hx i).trans (hy i).symm
      exact Prod.ext rfl hf
    · contradiction
    · contradiction
    · exact Prod.ext rfl (congrArg (fun l i => trim b T (l i).val) (Sum.inr.inj H))
  exact Prod.ext he H

end HilbertQuarter.Mesh
