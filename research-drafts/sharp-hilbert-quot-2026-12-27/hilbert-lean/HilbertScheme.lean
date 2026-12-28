import FieldQuotients

/-!
# Rank one: ideals of the polynomial ring

The rank-one comparison is valid over an arbitrary commutative ring. The
field-valued theorem uses finite colength in the ordinary polynomial ring.
-/
noncomputable section
namespace HilbertQuarter.HilbertScheme
open PolyModule QuotFunctor Coverage

variable {A : Type*} [CommRing A] {m n : ℕ} {p : Bool}

abbrev one (A : Type*) [CommRing A] (m : ℕ) : Free A m 1 ≃ₗ[Pol A m] Pol A m :=
  LinearEquiv.funUnique (Fin 1) _ _

def ideals (A : Type*) [CommRing A] (m : ℕ) : Kernel A m 1 ≃o Ideal (Pol A m) :=
  Submodule.orderIsoMapComap (one A m)

theorem power_eq (n : ℕ) :
    ideals A m (power A m 1 n) = maximal A m ^ n := by
  have ht : Submodule.map (one A m).toLinearMap ⊤ = ⊤ := (ideals A m).map_top
  rw [power,ideals,Submodule.orderIsoMapComap_apply,Submodule.map_smul'',ht]
  exact Ideal.mul_top _

def quotient (N : Kernel A m 1) :
    Target N ≃ₗ[A] (Pol A m ⧸ ideals A m N) :=
  (Submodule.Quotient.equiv N (ideals A m N) (one A m) rfl).restrictScalars A

theorem truncated (N : Kernel A m 1) :
    power A m 1 n ≤ N ↔ maximal A m ^ n ≤ ideals A m N := by
  rw [← (ideals A m).le_iff_le,power_eq]

variable {F : Type} [Field F]

def HilbertPoint (n : ℕ) (p : Bool) (I : Ideal (Pol F m)) :=
  FiniteDimensional F (Pol F m ⧸ I) ∧ Module.finrank F (Pol F m ⧸ I) = n ∧
    (p = true → maximal F m ^ n ≤ I)

theorem colength_iff (N : Kernel F m 1) :
    QuotPoint n p N ↔ HilbertPoint n p (ideals F m N) := by
  rw [QuotPoint,HilbertPoint,truncated,(quotient N).finrank_eq]
  exact and_congr_left fun _ =>
    ⟨fun _ => Module.Finite.equiv (quotient N),fun _ => Module.Finite.equiv (quotient N).symm⟩

abbrev scheme (K : Type) [Field K] (p : Bool) (m n : ℕ) := QuotScheme.scheme K p m 1 n

def fieldEquiv (K : Type) [Field K] (p : Bool) (F : Type) [Field F] [Algebra K F] (m n : ℕ) :
    QuotScheme.Points K p F m 1 n ≃ {I : Ideal (Pol F m) // HilbertPoint n p I} :=
  (QuotScheme.fieldEquiv K p F m 1 n).trans
    ((ideals F m).toEquiv.subtypeEquiv (fun N => colength_iff N))

open Lower in
theorem uniform_lower (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ∃ C, ∀ n : ℕ, C ≤ n → ∃ d : ℕ,
      (fac (m+1)*n)^(2*m) * k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1) * (k+1)^(2*m*(m+1)) ∧
      ∀ (K : Type) [Field K] [Infinite K] (p : Bool),
        ↑d ≤ topologicalKrullDim (scheme K p m n) := by
  obtain ⟨C,hC⟩ := QuotScheme.uniform_lower m hm k
  refine ⟨C,fun n hn => ?_⟩
  simpa [scheme] using hC 1 n (by decide) (by simpa)

end HilbertQuarter.HilbertScheme
