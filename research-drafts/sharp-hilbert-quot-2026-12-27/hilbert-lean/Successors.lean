import Interpolation

/-!
# Intertwining multiplication on a successor ideal

All successors are retained up to the weight cutoff. A successor
outside that ideal evaluates to zero, including at generic parameters.
-/
noncomputable section
namespace HilbertQuarter.Sample
open Branch Finset Matrix Polynomial
variable {J U B K F R : Type} [Fintype U] [DecidableEq U] [DecidableEq J] [CommRing R]
  [Field K] [Field F] [Algebra K F]

def edges (R : Type) [CommRing R] (a : B → Term J U) (u : U) :
    Matrix B B R := Matrix.of fun i j => if a i = next (a j) u then 1 else 0

theorem map_edges {S : Type} [CommRing S] (f : R →+* S) (a : B → Term J U) (u : U) :
    (edges R a u).map f = edges S a u := by
  ext i j
  simp [edges,apply_ite f]

variable {H m : J → ℕ} {s : Finset (Term J U)} {w : J → U → ℕ}

def Closed (w : J → U → ℕ) (H : J → ℕ) (s : Finset (Term J U)) : Prop :=
  ∀ a ∈ s, ∀ u, deg w (next a u) < H a.1 → next a u ∈ s

def Order (w : J → U → ℕ) (p : Keys m → U → R[X]) :=
  ∀ i u, X^(w i.1 u) ∣ p i u

omit [DecidableEq U] in
theorem cutoff {p : Keys m → U → R[X]} (hp : Order w p) {a : Term J U}
    (ha : H a.1 ≤ deg w a) :
    jet (lengths H m) (evalAt p a) = 0 := by
  funext ⟨i,k⟩
  by_cases h : a.1 = i.1
  · have hd := monomial_order a.2 (hp i)
    have hl : k.val < dot (w i.1) a.2 := k.isLt.trans_le (by
      unfold deg at ha
      rw [h] at ha
      exact ha)
    simpa [jet,evalAt,h] using X_pow_dvd_iff.mp hd k.val hl
  simp [jet,evalAt,h]

theorem eval_next (p : Keys m → U → R[X]) (a : Term J U) (u : U) (i : Keys m) :
    evalAt p (next a u) i = p i u * evalAt p a i := by
  by_cases h : a.1 = i.1 <;> simp [evalAt,next,h,value_raise]

variable [Fintype J]

theorem intertwine {p : Keys m → U → R[X]} (hp : Order w p) (hs : Closed w H s) (u : U) :
    series (lengths H m) (fun i => p i u) * matrix H s p =
      matrix H s p * edges R (fun a : s => a.val) u := by
  ext k a
  have hl : (series (lengths H m) (fun i => p i u) * matrix H s p) k a =
      jet (lengths H m) (evalAt p (next a.val u)) k := by
    rw [show evalAt p (next a.val u) = (fun i => p i u * evalAt p a.val i)
      from funext (eval_next p a.val u),← series_jet]
    rfl
  rw [hl,Matrix.mul_apply]
  by_cases h : next a.val u ∈ s
  · let b : s := ⟨_,h⟩
    rw [sum_eq_single b]
    · simp [b,matrix,edges]
    · intro j _ hne
      have hn : j.val ≠ next a.val u := fun e => hne (Subtype.ext e)
      simp [edges,hn]
    · simp
  · have hout : H a.val.1 ≤ deg w (next a.val u) :=
      le_of_not_gt fun ht => h (hs _ a.property _ ht)
    rw [cutoff hp hout]
    symm
    exact sum_eq_zero fun b _ => by
      have hn : b.val ≠ next a.val u := fun e => h (e ▸ b.property)
      simp [edges,hn]

end HilbertQuarter.Sample
