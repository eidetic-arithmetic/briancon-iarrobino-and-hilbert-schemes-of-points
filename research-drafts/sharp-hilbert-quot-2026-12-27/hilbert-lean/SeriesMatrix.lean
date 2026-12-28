import BranchBound

/-!
# Truncated multiplication, in a simultaneous family of strings

The outer polynomial variable is the uniformizer on one branch. Its
coefficients may themselves be polynomials in the degeneration parameter.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Polynomial Matrix Finset
variable {R S I : Type} [CommRing R] [CommRing S] {H : I → ℕ}

def jet (H : I → ℕ) (p : I → R[X]) : Keys H → R :=
  fun x => (p x.1).coeff x.2.val

def series [DecidableEq I] (H : I → ℕ) (p : I → R[X]) : Matrix (Keys H) (Keys H) R :=
  Matrix.of fun a b => if a.1 = b.1 ∧ b.2.val ≤ a.2.val then
    (p a.1).coeff (a.2.val - b.2.val) else 0

theorem jet_map (f : R →+* S) (p : I → R[X]) :
    f ∘ jet H p = jet H (fun i => (p i).map f) := by
  ext x
  simp [jet]

variable [DecidableEq I]

theorem series_map (f : R →+* S) (p : I → R[X]) :
    (series H p).map f = series H (fun i => (p i).map f) := by
  ext x y
  simp [series,apply_ite f]

variable [Fintype I]

theorem series_at (p : I → R[X]) (v : Keys H → R) (i : I) (k : Fin (H i)) :
    (series H p *ᵥ v) ⟨i,k⟩ =
      ∑ j : Fin (H i), if j.val ≤ k.val then
        (p i).coeff (k.val-j.val) * v ⟨i,j⟩ else 0 := by
  rw [mulVec,dotProduct,Fintype.sum_sigma,sum_eq_single i]
  · simp [series,ite_mul]
  · intro j _ hj
    simp [series,Ne.symm hj]
  · simp

theorem series_jet (p q : I → R[X]) :
    series H p *ᵥ jet H q = jet H (fun i => p i * q i) := by
  funext ⟨i,k⟩
  rw [series_at]
  change _ = (p i * q i).coeff k.val
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f := fun j => if j ≤ k.val then (p i).coeff (k.val-j) * (q i).coeff j else 0
  change ∑ j : Fin (H i), f j.val = _
  rw [Fin.sum_univ_eq_sum_range]
  have he : ∑ j ∈ range (H i), f j = ∑ j ∈ range (k.val+1), f j := by
    symm
    apply sum_subset (range_mono k.isLt)
    intro j _ hj
    simp only [mem_range] at hj
    simp [f,show ¬j ≤ k.val by omega]
  rw [he]
  exact sum_congr rfl fun j hj => by simp [f,show j ≤ k.val from Nat.le_of_lt_succ (mem_range.mp hj),
    mul_comm]

theorem series_zero_at {F : Type} [Field F] {p : I → F[X]} {i : I} (hp : p i = 0)
    (v : Keys H → F) : slice i (series H p *ᵥ v) = 0 := by
  ext k
  change (series H p *ᵥ v) ⟨i,k⟩ = 0
  simp [series_at,hp]

theorem series_term_at {F : Type} [Field F] {p : I → F[X]} {i : I} {a : ℕ} {c : F}
    (hp : p i = C c * X^a) (v : Keys H → F) :
    slice i (series H p *ᵥ v) = scaled (H i) a c (slice i v) := by
  ext k
  change (series H p *ᵥ v) ⟨i,k⟩ = _
  rw [series_at,scaled,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,shift_apply,hp]
  by_cases h : a ≤ k.val
  · let j : Fin (H i) := ⟨k.val - a,by omega⟩
    rw [sum_eq_single j]
    · simp [coeff_C_mul,coeff_X_pow,j,h,show k.val-(k.val-a)=a by omega]
    · intro l _ hl
      have hh : l.val ≠ k.val-a := fun e => hl (Fin.ext e)
      by_cases hm : l.val ≤ k.val
      · simp [hm,coeff_C_mul,coeff_X_pow,show k.val-l.val ≠ a by omega]
      · simp [hm]
    · simp
  · simp only [h,↓reduceIte,mul_zero]
    exact sum_eq_zero fun j _ => by
      simp [coeff_C_mul,coeff_X_pow,show k.val-j.val ≠ a by omega]

end HilbertQuarter.Branch
