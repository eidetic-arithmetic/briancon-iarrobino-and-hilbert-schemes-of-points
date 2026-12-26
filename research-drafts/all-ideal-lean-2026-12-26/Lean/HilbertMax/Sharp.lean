import HilbertMax.Global
import HilbertProfile.Stable

/-!
# The sharp bound, including the equality case

The stable profile theorem applies to the single diagram extracted from
an arbitrary ideal. Equality of the normalized dimensions recovers the
whole length, hence a single support point, and forces the simplex.
The detected power containment is equality by colength.
-/

noncomputable section
namespace HilbertMax
open Module Finset

variable {K : Type*} [Field K] [IsAlgClosed K] {m r k : ℕ}

def referenceLength (r k : ℕ) : ℕ := (k+r-1).choose r

def referenceTangent (r k : ℕ) : ℕ :=
  (k+r-2).choose (r-1) * (k+r-1).choose (r-1)

theorem referenceLength_pos (r : ℕ) (hk : 1 ≤ k) : 0 < referenceLength r k :=
  Nat.choose_pos (by omega)

omit [IsAlgClosed K] in
theorem point_reference (p : Fin r → K) (hk : 1 ≤ k) :
    lengthK (pointIdeal p ^ k) = referenceLength r k :=
  point_length p hk

omit [IsAlgClosed K] in
theorem point_reference_lower (hr : 1 ≤ r) (p : Fin r → K) (hk : 1 ≤ k) :
    referenceTangent r k ≤ tang (pointIdeal p ^ k) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [referenceTangent,show k+l.succ-2 = k+l-1 by omega,show k+l.succ-1 = k+l by omega,
    Nat.succ_sub_one]
  exact point_lower p hk

private theorem scaled_aux (hm : 1 ≤ m) (hk : 1 ≤ k) (I : Ideal (Poly K (m+2)))
    (hp : 0 < lengthK I) (hn : lengthK I ≤ (k+m+1).choose (m+2)) :
    let n := (k+m+1).choose (m+2)
    let t := (k+m).choose (m+1) * (k+m+1).choose (m+1)
    tang I * n ≤ t * lengthK I ∧
      (tang I * n = t * lengthK I →
        lengthK I = n ∧ ∃ p : Fin (m+2) → K, I = pointIdeal p ^ k) := by
  intro n t
  obtain ⟨D,hl,hs,hd,hd',ht,hv⟩ := global_specialization I hp
  obtain ⟨hu,he⟩ := stable_bound hm hk D hl hs hd (hd'.trans hn)
  refine ⟨compare_ratio hd ht hu, fun h => ?_⟩
  have hb : finrank ℚ (arrows ℚ D) * n = t * D.card := by
    apply le_antisymm hu
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      t * D.card * lengthK I = t * lengthK I * D.card := by ring
      _ = tang I * D.card * n := by rw [← h]; ring
      _ ≤ finrank ℚ (arrows ℚ D) * lengthK I * n := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  obtain ⟨heD,hdeg⟩ := he hb
  have heI : lengthK I = n := le_antisymm hn (heD.symm.trans_le hd')
  obtain ⟨p,hp'⟩ := hv (heD.trans heI.symm)
  refine ⟨heI,p,?_⟩
  have := point_finite p k
  symm
  apply ideal_eq_of_length (hp' k hdeg)
  rw [point_length p hk,heI,show k+(m+2)-1 = k+m+1 by omega]

theorem scaled_bound (hr : 3 ≤ r) (hk : 1 ≤ k) (I : Ideal (Poly K r))
    (hp : 0 < lengthK I) (hn : lengthK I ≤ referenceLength r k) :
    tang I * referenceLength r k ≤ referenceTangent r k * lengthK I ∧
      (tang I * referenceLength r k = referenceTangent r k * lengthK I →
        lengthK I = referenceLength r k ∧ ∃ p : Fin r → K, I = pointIdeal p ^ k) := by
  obtain ⟨m,rfl⟩ : ∃ m, r = m+2 := ⟨r-2,by omega⟩
  unfold referenceLength at hn ⊢
  unfold referenceTangent
  rw [show k+(m+2)-1 = k+m+1 by omega] at hn ⊢
  rw [show k+(m+2)-2 = k+m by omega,show m+2-1 = m+1 by omega]
  exact scaled_aux (by omega) hk I hp hn

theorem full_bound (hr : 3 ≤ r) (hk : 1 ≤ k) (I : Ideal (Poly K r))
    (hn : lengthK I = referenceLength r k) :
    tang I ≤ referenceTangent r k ∧
      (tang I = referenceTangent r k ↔ ∃ p : Fin r → K, I = pointIdeal p ^ k) := by
  have hp := referenceLength_pos r hk
  obtain ⟨hb,he⟩ := scaled_bound hr hk I (hn ▸ hp) hn.le
  rw [hn] at hb
  have ht := Nat.le_of_mul_le_mul_right hb hp
  refine ⟨ht,fun h => (he (by rw [h,hn])).2,?_⟩
  rintro ⟨p,rfl⟩
  exact le_antisymm ht (point_reference_lower (by omega) p hk)

theorem shorter_bound (hr : 3 ≤ r) (hk : 1 ≤ k) (I : Ideal (Poly K r))
    (hp : 0 < lengthK I) (hn : lengthK I < referenceLength r k) :
    tang I * referenceLength r k < referenceTangent r k * lengthK I := by
  obtain ⟨hb,he⟩ := scaled_bound hr hk I hp hn.le
  exact lt_of_le_of_ne hb (fun h => hn.ne (he h).1)

end HilbertMax
