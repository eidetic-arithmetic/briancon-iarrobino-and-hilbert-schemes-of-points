import SampleRows
import TermOrder

/-!
# Monomials in independently labelled pieces

A label identifies the cut piece, including the generator position.
Exponents are unrestricted natural numbers, even for terms outside the
original finite box.
-/
noncomputable section
namespace HilbertQuarter.Sample
open Finset Polynomial Branch

abbrev Term (J U : Type) := J × (U → ℕ)

variable {U J R K : Type} [Fintype U] [CommRing R] [Field K]

def dot (w β : U → ℕ) := ∑ u, w u * β u
def deg (w : J → U → ℕ) (a : Term J U) := dot (w a.1) a.2
def value (p : U → R) (β : U → ℕ) := ∏ u, p u ^ β u

theorem dot_mono {w α β : U → ℕ} (h : α ≤ β) : dot w α ≤ dot w β :=
  sum_le_sum fun u _ => Nat.mul_le_mul_left _ (h u)

theorem monomial_order {w : U → ℕ} (β : U → ℕ) {p : U → R[X]}
    (h : ∀ u, X ^ w u ∣ p u) :
    X ^ dot w β ∣ value p β := by
  rw [dot,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro u _
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (h u) _

theorem value_code (z : K) (w g β : U → ℕ) (i : ℕ) :
    value (fun u => C ((z ^ g u)^i) * X ^ w u) β =
      C ((z ^ dot g β)^i) * X ^ dot w β := by
  simp only [value,mul_pow,Finset.prod_mul_distrib,← _root_.map_pow,← _root_.map_prod]
  congr 2
  · rw [dot,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow]
    exact prod_congr rfl fun u _ => by rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; ring
  · simp [dot,← pow_mul,Finset.prod_pow_eq_pow_sum]

theorem code (s : Finset (Term J U)) :
    ∃ g : U → ℕ, ∀ a ∈ s, ∀ b ∈ s, dot g a.2 = dot g b.2 → a.2 = b.2 := by
  let n := s.sup (fun b => univ.sup b.2) + 1
  let r := Fintype.card U
  let e := Fintype.equivFin U
  have hn (a) (ha : a ∈ s) (u) : a.2 u < n :=
    Nat.lt_add_one_of_le ((le_sup (f := a.2) (mem_univ u)).trans
      (le_sup (f := fun b => univ.sup b.2) ha))
  let f := fun a (ha : a ∈ s) => (⟨0,fun u => ⟨a.2 u,hn a ha u⟩⟩ : Box.Idx U 1 n)
  let g := Box.priority 1 n e
  refine ⟨g,?_⟩
  intro a ha b hb he
  have ht : f a ha = f b hb := by
    apply Box.priority_inj e
    simpa [f,Box.weight,dot] using he
  funext u
  exact congrArg (fun x => (x.2 u).val) ht

theorem samples (K : Type) [Field K] [Infinite K] (s : Finset (Term J U)) :
    ∃ (g : U → ℕ) (z : K), ∀ a b : s, a.val.1 = b.val.1 →
      z ^ dot g a.val.2 = z ^ dot g b.val.2 → a = b := by
  classical
  obtain ⟨g,hg⟩ := code s
  obtain ⟨z,hz⟩ := powers K (s.image fun a => dot g a.2)
  exact ⟨g,z,fun a b e h => Subtype.ext (Prod.ext e (hg _ a.property _ b.property
    (hz (mem_image_of_mem _ a.property) (mem_image_of_mem _ b.property) h)))⟩

variable [DecidableEq U]

def raise (β : U → ℕ) (u : U) := Function.update β u (β u + 1)
def next (a : Term J U) (u : U) : Term J U := (a.1,raise a.2 u)

theorem dot_raise (w β : U → ℕ) (u : U) : dot w (raise β u) = dot w β + w u := by
  have e : (fun j => w j * raise β u j) =
      Function.update (fun j => w j * β j) u (w u * (β u+1)) := by
    ext j
    by_cases h : j = u <;> simp [h,raise]
  rw [dot,dot,e,Finset.sum_update_of_mem (mem_univ u),← Finset.add_sum_erase _ _ (mem_univ u)]
  rw [Finset.sdiff_singleton_eq_erase,Nat.mul_add,mul_one]
  omega

theorem value_raise (p : U → R) (β : U → ℕ) (u : U) :
    value p (raise β u) = p u * value p β := by
  have e : (fun j => p j ^ raise β u j) =
      Function.update (fun j => p j ^ β j) u (p u ^ (β u+1)) := by
    ext j
    by_cases h : j = u <;> simp [h,raise]
  rw [value,value,e,Finset.prod_update_of_mem (mem_univ u),Finset.sdiff_singleton_eq_erase]
  rw [← Finset.mul_prod_erase _ (fun j => p j ^ β j) (mem_univ u),pow_succ',mul_assoc]

end HilbertQuarter.Sample
