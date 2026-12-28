import Subquotient

/-!
# Initial matrices of a filtered action

The weight of row i plus c(u) is at least the weight of column j
plus b(u). This permits negative operator degrees b(u) - c(u).
Retain every entry with equality. In particular
cutting interactions between successive blocks of a filtration can
only increase the upper bound on subspace parameters.
-/
noncomputable section
namespace HilbertQuarter.Invariant
open Plucker Parameters Matrix Polynomial
open scoped Polynomial

variable {K F I U : Type} [Field K] [Field F] [Algebra K F]

def Filtered (A : U → Matrix I I K) (a : I → ℕ) (b c : U → ℕ) :=
  ∀ u i j, A u i j ≠ 0 → a j + b u ≤ a i + c u

def initial (A : U → Matrix I I K) (a : I → ℕ) (b c : U → ℕ) (u : U) :=
  Matrix.of fun i j => if a i + c u = a j + b u then A u i j else 0

def family (A : U → Matrix I I K) (a : I → ℕ) (b c : U → ℕ) (u : U) :=
  Matrix.of fun i j => C (A u i j) * X ^ (a i + c u - (a j + b u))

def diagonal (a : I → ℕ) (t : F) : (I → F) →ₗ[F] (I → F) where
  toFun v i := t ^ a i * v i
  map_add' v w := by ext; simp [mul_add]
  map_smul' c v := by ext; simp [mul_left_comm]

theorem diagonal_inj (a : I → ℕ) {t : F} (ht : t ≠ 0) :
    Function.Injective (diagonal a t) := by
  intro v w hv
  funext i
  exact mul_left_cancel₀ (pow_ne_zero (a i) ht) (congrFun hv i)

theorem diagonal_rat (K : Type) [Field K] [Algebra K F] (a : I → ℕ) (t : F) :
    Rational (generated K (fun _ : Unit => t)) (diagonal a t) := by
  intro E f v
  funext i
  have h : t ∈ E := E.algebraMap_mem ⟨t,mem K (fun _ : Unit => t) ()⟩
  exact commute_scalar f (pow_mem h (a i)) (v i)

variable {A : U → Matrix I I K} {a : I → ℕ} {b c : U → ℕ}

theorem at_zero (h : Filtered A a b c) :
    atParam (family A a b c) (0 : K) = initial A a b c := by
  funext u
  ext i j
  by_cases h0 : A u i j = 0
  · simp [atParam,initial,family,h0]
  by_cases he : a i + c u = a j + b u
  · simp [atParam,initial,family,he]
  have hn : a i + c u - (a j + b u) ≠ 0 := by have := h u i j h0; omega
  simp [atParam,initial,family,he,zero_pow hn]

variable [Fintype I]

theorem intertwine (h : Filtered A a b c) (t : F) (u : U) (v : I → F) :
    (t ^ b u) • (atParam (family A a b c) t u *ᵥ diagonal a t v) =
    t ^ c u • diagonal a t (extend A F u *ᵥ v) := by
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,diagonal,LinearMap.coe_mk,AddHom.coe_mk,
    atParam,family,extend,mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    map_mul,aeval_C,map_pow,aeval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h0 : A u i j = 0
  · simp [h0]
  have ha : t ^ c u * t ^ a i = t ^ b u * t ^ (a i + c u - (a j + b u)) * t ^ a j := by
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    have := h u i j h0
    omega
  rw [← mul_assoc (t ^ c u) (t ^ a i),ha]
  ac_rfl

variable [DecidableEq I]

theorem filtered_bound (h : Filtered A a b c) {d : Cardinal} (hd : Bound (initial A a b c) d) :
    Bound A d := by
  rw [← at_zero h] at hd
  apply Bound.family (family A a b c) hd
  intro F _ _ t ht
  apply embedding (diagonal a t) (diagonal_rat K a t) (diagonal_inj a ht.ne_zero)
  intro W hW u v hv
  have hm : (t ^ b u) • (atParam (family A a b c) t u *ᵥ diagonal a t v) ∈
      W.map (diagonal a t) := by
    rw [intertwine h]
    exact (W.map (diagonal a t)).smul_mem _ ⟨_,hW u v hv,rfl⟩
  exact (Submodule.smul_mem_iff _ (pow_ne_zero (b u) ht.ne_zero)).mp hm

end HilbertQuarter.Invariant
