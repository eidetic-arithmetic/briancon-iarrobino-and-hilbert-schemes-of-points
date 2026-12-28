import StringMap

/-!
# Exact pair bound on the full source

The primary and secondary directions may be exchanged. The smaller
product of the two crossing orders bounds the dimension. Equal slopes
use only the displayed separation condition on coefficients.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {F : Type} [Field F] {N M a b d e : ℕ} {c f u v : F}

def lastRows (a e : ℕ) : (Str F N →ₗ[F] Str F M) →ₗ[F] ((Fin a × Fin e) → F) where
  toFun Z p := if h : p.2.val < M then Z (axis N p.1.val) ⟨M-1-p.2.val,by omega⟩ else 0
  map_add' x y := by ext p; by_cases h : p.2.val < M <;> simp [h]
  map_smul' z x := by ext p; by_cases h : p.2.val < M <;> simp [h]

def two (N M a b d e : ℕ) (c f u v : F) :=
  intertwine ⊤ (scaled N a c) (scaled M b f) ⊓
    intertwine ⊤ (scaled N d u) (scaled M e v)

theorem two_iff {Z : Str F N →ₗ[F] Str F M} :
    Z ∈ two N M a b d e c f u v ↔ Links Z a b c f ∧ Links Z d e u v := by
  simp [two,intertwines,Links]

theorem first_cross (N M : ℕ) (ha : 0 < a) (hc : c ≠ 0) (hv : v ≠ 0)
    (sl : a*e ≤ d*b) (sep : a*e = d*b → c^d*v^a ≠ u^a*f^d) :
    finrank F (two N M a b d e c f u v) ≤ a*e := by
  let H := two N M a b d e c f u v
  let R := (lastRows a e).comp H.subtype
  have hi : Function.Injective R := by
    intro x y he
    apply sub_eq_zero.mp
    let Z := x - y
    have hz : R Z = 0 := (map_sub R x y).trans (sub_eq_zero.mpr he)
    change Z = 0
    have ⟨hx,hu⟩ := two_iff.mp Z.property
    apply Subtype.ext
    apply determined ha hc hv hx hu sl sep
    intro i hi z ht
    let p : Fin a × Fin e := (⟨i,hi⟩,⟨M-1-z.val,by omega⟩)
    have hp : p.2.val < M := by dsimp [p]; omega
    have he := congrFun hz p
    change (if h : p.2.val < M then Z.val (axis N i) ⟨M-1-p.2.val,by omega⟩ else 0) = 0 at he
    rw [dite_eq_left hp,show (⟨M-1-p.2.val,_⟩ : Fin M) = z from
      Fin.ext (by dsimp [p]; omega)] at he
    exact he
  simpa [H,finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem cross (N M : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hc : c ≠ 0) (hf : f ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (sep : a*e = d*b → c^d*v^a ≠ u^a*f^d) :
    finrank F (two N M a b d e c f u v) ≤ min (a*e) (d*b) := by
  rcases le_total (a*e) (d*b) with h | h
  · rw [min_eq_left h]
    exact first_cross N M ha hc hv h sep
  · rw [min_eq_right h,two,inf_comm]
    exact first_cross N M hd hu hf h (fun he => (sep he.symm).symm)

end HilbertQuarter.Branch
