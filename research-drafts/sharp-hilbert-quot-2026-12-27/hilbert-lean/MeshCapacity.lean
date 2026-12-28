import MeshMass

/-!
# Counting complete successor slices in boxes

Division in one horizontal coordinate accounts for the congruence
of index d imposed by a vertical weight d. The box here contains
the successors, which can extend beyond the original terms.
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Branch Sample
variable {U J B : Type} [Fintype U] [DecidableEq U]

theorem cancel_mod {d c x y : ℕ} (hc : Nat.Coprime d c)
    (h : c*x ≡ c*y [MOD d]) : x ≡ y [MOD d] := by
  rcases le_total x y with hxy | hyx
  · apply (Nat.modEq_iff_dvd' hxy).mpr
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hxy)).mp h
  · symm
    apply (Nat.modEq_iff_dvd' hyx).mpr
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hyx)).mp h.symm

theorem same_other {w x y : U → ℕ} (j : U)
    (h : ∀ i, i ≠ j → x i = y i) :
    dot w x + w j * y j = dot w y + w j * x j := by
  have he : (∑ i ∈ univ.erase j, w i * x i) = ∑ i ∈ univ.erase j, w i * y i :=
    sum_congr rfl fun i hi => congrArg (w i * ·) (h i (mem_erase.mp hi).1)
  unfold dot
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun i => w i * y i) (mem_univ j),he]
  ac_rfl

theorem one_missing {w x y : U → ℕ} (j : U)
    (hj : 0 < w j) (h : ∀ i, i ≠ j → x i = y i) (hs : dot w x = dot w y) :
    x = y := by
  have he := same_other j h (w := w)
  rw [hs] at he
  have hxy := (Nat.mul_left_cancel hj (Nat.add_left_cancel he)).symm
  funext i
  by_cases hi : i = j
  · exact hi ▸ hxy
  · exact h i hi

theorem slice_drop (E : Finset (U → ℕ)) (w origin widths : U → ℕ) (j : U)
    (hj : 0 < w j) (n : ℕ)
    (h : ∀ x ∈ E, dot w x = n ∧ ∀ i, i ≠ j → origin i ≤ x i ∧ x i < origin i + widths i) :
    E.card ≤ ∏ i : {i : U // i ≠ j}, widths i := by
  classical
  let f : E → (i : {i : U // i ≠ j}) → Fin (widths i) :=
    fun x i => ⟨x.val i - origin i,by
      have hh := (h _ x.property).2 i i.property
      omega⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply one_missing j hj _ ((h _ x.property).1.trans (h _ y.property).1.symm)
    intro i hi
    have h0 := congrArg Fin.val (congrFun he ⟨i,hi⟩)
    have hx := (h _ x.property).2 i hi
    have hy := (h _ y.property).2 i hi
    change x.val i - origin i = y.val i - origin i at h0
    omega
  simpa only [Fintype.card_coe,Fintype.card_pi,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

theorem congruence_of_slice {w x y : U → ℕ} {j k : U} (hjk : j ≠ k)
    (hg : Nat.Coprime (w j) (w k)) (h : ∀ i, i ≠ j → i ≠ k → x i = y i)
    (hs : dot w x = dot w y) : x k ≡ y k [MOD w j] := by
  have hm (z : U → ℕ) : dot w z =
      (∑ i ∈ (univ.erase j).erase k, w i * z i) + w k * z k + w j * z j := by
    unfold dot
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hjk.symm,mem_univ k⟩),sum_erase_add _ _ (mem_univ j)]
  have he : (∑ i ∈ (univ.erase j).erase k, w i * x i) =
      ∑ i ∈ (univ.erase j).erase k, w i * y i :=
    sum_congr rfl fun i hi => congrArg (w i * ·)
      (h i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1)
  rw [hm,hm,he] at hs
  have ho : w j * x j ≡ w j * y j [MOD w j] := by
    simp [Nat.ModEq]
  have heq := Nat.ModEq.refl (n := w j) (∑ i ∈ (univ.erase j).erase k, w i * y i)
  have hsum := (show _ ≡ _ [MOD w j] from congrArg (· % w j) hs)
  exact cancel_mod hg ((Nat.ModEq.add_left_cancel heq) (ho.add_right_cancel hsum))

theorem slice_congruence (E : Finset (U → ℕ)) (w origin widths : U → ℕ)
    {j k : U} (hjk : j ≠ k) (hj : 0 < w j) (hc : Nat.Coprime (w j) (w k))
    (n : ℕ) (h : ∀ x ∈ E, dot w x = n ∧ ∀ i, i ≠ j → origin i ≤ x i ∧
        x i < origin i + if i = k then widths i * w j else widths i) :
    E.card ≤ ∏ i : {i : U // i ≠ j}, widths i := by
  classical
  let f : E → (i : {i : U // i ≠ j}) → Fin (widths i) :=
    fun x i => ⟨if i.val = k then (x.val i - origin i) / w j else x.val i - origin i,by
      have hh := (h _ x.property).2 i i.property
      split_ifs with he
      · apply (Nat.div_lt_iff_lt_mul hj).mpr
        simp only [he,ite_true] at hh
        have he' : i.val = k := he
        simp only [he'] at ⊢

        omega
      · simp only [he,ite_false] at hh
        omega⟩
  have hf : Function.Injective f := by
    intro x y he
    have ho (i : U) (hi : i ≠ j) (hi' : i ≠ k) : x.val i = y.val i := by
      have hh := congrArg Fin.val (congrFun he ⟨i,hi⟩)
      change (if i = k then (x.val i - origin i) / w j else x.val i - origin i) = _ at hh
      change _ = (if i = k then (y.val i - origin i) / w j else y.val i - origin i) at hh
      simp only [hi',ite_false] at hh
      have hx := ((h _ x.property).2 i hi).1
      have hy := ((h _ y.property).2 i hi).1
      omega
    have hs := (h _ x.property).1.trans (h _ y.property).1.symm
    have hm := congruence_of_slice hjk hc ho hs
    have hk : x.val k = y.val k := by
      have hh := congrArg Fin.val (congrFun he ⟨k,hjk.symm⟩)
      have hh' : (x.val k - origin k) / w j = (y.val k - origin k) / w j := by
        simpa [f] using hh
      have hx := ((h _ x.property).2 k hjk.symm).1
      have hy := ((h _ y.property).2 k hjk.symm).1
      have ht := hm.sub hx hy (Nat.ModEq.refl (origin k))
      unfold Nat.ModEq at ht
      have h1 := Nat.mod_add_div (x.val k - origin k) (w j)
      have h2 := Nat.mod_add_div (y.val k - origin k) (w j)
      rw [hh',ht] at h1
      omega
    apply Subtype.ext
    apply one_missing j hj _ hs
    intro i hi
    by_cases hi' : i = k
    · exact hi' ▸ hk
    · exact ho i hi hi'
  simpa only [Fintype.card_coe,Fintype.card_pi,Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

variable {a : B → Term J U}

omit [DecidableEq U] in
theorem successor_width {w x y : U → ℕ} (h : x ≤ y) (i : U) :
    w i * (y i - x i) ≤ dot w y - dot w x := by
  have hs : dot w y = dot w x + dot w (fun i => y i - x i) := by
    unfold dot
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← Nat.mul_add,Nat.add_sub_of_le (h j)]
  rw [hs,Nat.add_sub_cancel_left]
  exact single_le_sum (fun j _ => Nat.zero_le (w j * (y j - x j))) (mem_univ i)

omit [DecidableEq U] in
theorem successor_box (j : J) (w origin widths : U → ℕ) {H G : ℕ}
    (h : ∀ x, (a x).1 = j → H ≤ dot w (a x).2 + G + 1 ∧
      ∀ i, origin i ≤ (a x).2 i ∧ (a x).2 i < origin i + widths i)
    {β : U → ℕ} (hβ : Hits a j β) (ht : dot w β < H) (i : U) (hi : 0 < w i) :
    origin i ≤ β i ∧ β i < origin i + (widths i + G / w i) := by
  obtain ⟨x,hx,hxy⟩ := hβ
  have hk := (h x hx).2 i
  have hg := successor_width (w := w) hxy i
  have hh := (h x hx).1
  have hd : β i - (a x).2 i ≤ G / w i := by
    apply (Nat.le_div_iff_mul_le hi).mpr
    rw [mul_comm]
    omega
  have hxy' : (a x).2 i ≤ β i := hxy i
  omega

end HilbertQuarter.Mesh
