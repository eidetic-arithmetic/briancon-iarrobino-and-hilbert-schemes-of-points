import WeightedTerms

/-!
# Simultaneous interpolation of all weight slices in all pieces

A column is the truncated evaluation of a monomial on the copies of
its own piece. The chosen point t=1 is a Vandermonde system in each
weight. This proves injectivity at the transcendental parameter.
-/
noncomputable section
namespace HilbertQuarter.Sample
open Finset Branch Polynomial Matrix
variable {U J R S K F : Type} [CommRing R] [CommRing S] [Field K] [Field F] [Algebra K F]
  [Fintype U] [DecidableEq J] {m H : J → ℕ} {s : Finset (Term J U)} {w : J → U → ℕ}
  {σ : Keys m → Slope} {side : Keys m → Bool}

abbrev weights (w : J → U → ℕ) (m : J → ℕ) (i : Keys m) := w i.1

def evalAt (p : Keys m → U → R[X]) (a : Term J U) (i : Keys m) : R[X] :=
  if a.1 = i.1 then value (p i) a.2 else 0

def matrix (H : J → ℕ) (s : Finset (Term J U)) (p : Keys m → U → R[X]) :
    Matrix (Keys (lengths H m)) s R :=
  Matrix.of fun k b => jet (lengths H m) (evalAt p b.val) k

theorem matrix_map (f : R →+* S) (p : Keys m → U → R[X]) :
    (matrix H s p).map f = matrix H s (fun i u => (p i u).map f) := by
  ext ⟨i,k⟩ b
  by_cases h : b.val.1 = i.1
  · simp only [matrix,Matrix.map_apply,Matrix.of_apply,jet,evalAt,h,↓reduceIte]
    rw [← coeff_map,value,value,Polynomial.map_prod]
    simp
  simp [matrix,jet,evalAt,h]

def Enough (w : J → U → ℕ) (H m : J → ℕ) (s : Finset (Term J U)) : Prop :=
  (∀ a ∈ s, deg w a < H a.1) ∧
  ∀ j k, (bin (fun a : s => a.val.1) (fun a => deg w a.val) j k).card ≤ m j

def points (g : U → ℕ) (z : K) (i : Keys m) (u : U) := (z ^ g u)^i.2.val

theorem at_one (D : Sorting K (weights w m) σ side) (g : U → ℕ) (z : K)
    (j : J) (i : Fin (m j)) (k : Fin (H j)) (b : s) :
    (matrix H s (D.form (points g z))).map (aeval (1 : K)) ⟨⟨j,i⟩,k⟩ b =
      if b.val.1 = j ∧ deg w b.val = k.val then (z ^ dot g b.val.2)^i.val else 0 := by
  change (matrix H s (D.form (points g z))).map (aeval (1 : K)).toRingHom _ b = _
  rw [matrix_map]
  by_cases hj : b.val.1 = j
  · simp only [matrix,Matrix.of_apply,jet,evalAt,hj,↓reduceIte,Sorting.form,raw_one,
      points,weights,value_code,coeff_C_mul,coeff_X_pow,deg,true_and]
    simp [eq_comm]
  simp [hj,matrix,jet,evalAt]

theorem interpolation [Fintype J] [Infinite K] (D : Sorting K (weights w m) σ side)
    (hs : Enough w H m s) :
    ∃ v : Keys m → U → K,
      ∀ (F : Type) [Field F] [Algebra K F] (t : F), Transcendental K t →
        Function.Injective ((matrix H s (D.form v)).map (aeval t)).mulVec := by
  classical
  obtain ⟨g,z,hz⟩ := samples K s
  refine ⟨points g z,?_⟩
  intro F _ _ t ht
  apply generic_inj ht
  exact injective (owner := fun a : s => a.val.1) (deg := fun a => deg w a.val)
    (fun a => hs.1 _ a.property) hs.2 hz (at_one D g z)

end HilbertQuarter.Sample
