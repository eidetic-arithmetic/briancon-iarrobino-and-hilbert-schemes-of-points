import MeshAlgebraicSpread
import MeshBasicOpenColumns
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Spreading polynomial witnesses and quotient-column certificates -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.AlgebraicSpread
open MvPolynomial Matrix BasicOpenColumns

variable {R Q G : Type} [CommRing R] [IsDomain R] [qField : Field Q] [rqAlg : Algebra R Q]
    [rqFrac : IsFractionRing R Q] [Field G] [qgAlg : Algebra Q G] [Algebra R G]
    [rqg : IsScalarTower R Q G] [qg : Algebra.IsAlgebraic Q G]

include qField rqAlg rqFrac qgAlg rqg qg in
/-- All polynomial equalities in finitely many algebraic witness entries
specialize together on a dense basic open, even for an infinite set of
equalities. -/
theorem finite_polynomial_identities {U : Type} [Finite U] (x : U → G) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
        ∃ y : U → AlgebraicClosure F, ∀ f : MvPolynomial U R,
          eval₂Hom (algebraMap R G) x f = 0 →
          eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp ψ) y f = 0 := by
  obtain ⟨r,hr,S,_,_,j,y,hj,hy,hopen⟩ := finite_model (R := R) (Q := Q) x
  refine ⟨r,hr,basicOpen_dense r hr,?_⟩
  intro F _ ψ hψ
  obtain ⟨σ,hσ⟩ := hopen F ψ hψ
  refine ⟨σ ∘ y,?_⟩
  intro f hf
  have he := MvPolynomial.map_eval₂Hom (algebraMap R S) y j.toRingHom f
  have hc : j.toRingHom.comp (algebraMap R S) = algebraMap R G := RingHom.ext j.commutes
  change j (eval₂Hom (algebraMap R S) y f) = eval₂Hom _ (j ∘ y) f at he
  rw [hc,hy,hf] at he
  have h := hj (he.trans (map_zero j).symm)
  have hmap := MvPolynomial.map_eval₂Hom (algebraMap R S) y σ f
  rw [hσ,h,map_zero] at hmap
  exact hmap.symm

variable {U I C B : Type} [Finite U] [Fintype I] [Fintype C]

abbrev evalFamily {F : Type} [CommRing F] (f : R →+* F) (x : U → F)
    {D : Type} (w : D → C → MvPolynomial U R) :
    D → C → F := mapFamily (eval₂Hom f x) w

include qField rqAlg rqFrac qgAlg rqg qg in
set_option maxHeartbeats 700000 in
/-- Keep the same polynomial equations and the same selected columns
independent modulo the specified tail columns at every geometric point of
a dense basic open. All entries of both column families are polynomial in
the original finite tuple of witnesses. -/
theorem finite_polynomial_quotientColumns (x : U → G)
    (tail : B → C → MvPolynomial U R) (v : I → C → MvPolynomial U R)
    (hi : Function.Injective (quotientColumns
      (evalFamily (algebraMap R G) x tail) (evalFamily (algebraMap R G) x v))) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
        ∃ y : U → AlgebraicClosure F,
          (∀ f : MvPolynomial U R, eval₂Hom (algebraMap R G) x f = 0 →
            eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp ψ) y f = 0) ∧
          Function.Injective (quotientColumns
            (evalFamily ((algebraMap F (AlgebraicClosure F)).comp ψ) y tail)
            (evalFamily ((algebraMap F (AlgebraicClosure F)).comp ψ) y v)) := by
  let t := evalFamily (algebraMap R G) x tail
  let u := evalFamily (algebraMap R G) x v
  obtain ⟨a,ha,M,ht,hu⟩ := cleared_left_inverse (K := G) t u (by
    change Function.Injective (quotientColumns t u)
    exact hi)
  let W := U ⊕ (I × C) ⊕ Bool
  let x' : W → G := Sum.elim x (Sum.elim (fun q : I × C => M q.1 q.2) (fun b : Bool => b.rec a⁻¹ a))
  obtain ⟨r,hr,hdense,H⟩ := finite_polynomial_identities (R := R) (Q := Q) x'
  refine ⟨r,hr,hdense,?_⟩
  intro F _ ψ hψ
  obtain ⟨z,hz⟩ := H F ψ hψ
  let ψ' := (algebraMap F (AlgebraicClosure F)).comp ψ
  let y := z ∘ Sum.inl
  let E := eval₂Hom ψ' z
  let E₀ := eval₂Hom (algebraMap R G) x'
  let M' : Matrix I C (AlgebraicClosure F) := fun i j => z (.inr (.inl (i,j)))
  let a' := z (.inr (.inr true))
  let b' := z (.inr (.inr false))
  have hn (p : MvPolynomial U R) :
      E (rename Sum.inl p) = eval₂Hom ψ' y p := by simp only [E,eval₂Hom_rename]; rfl
  have hn₀ (p : MvPolynomial U R) :
      E₀ (rename Sum.inl p) = eval₂Hom (algebraMap R G) x p := by
    simp only [E₀,eval₂Hom_rename]
    rfl
  have ha'b' : a' * b' = 1 := by
    let p : MvPolynomial W R := X (.inr (.inr true)) * X (.inr (.inr false)) - 1
    have hp : E₀ p = 0 := by
      simp only [p,map_sub,map_mul,map_one,E₀,eval₂Hom_X',x',Sum.elim_inr,
        mul_inv_cancel₀ ha,sub_self]
    have h := hz p hp
    change E p = 0 at h
    simpa only [p,map_sub,map_mul,map_one,E,eval₂Hom_X',a',b',sub_eq_zero] using h
  have ha' : a' ≠ 0 := by
    intro h
    rw [h,zero_mul] at ha'b'
    exact zero_ne_one ha'b'
  have htail (b : B) : M' *ᵥ evalFamily ψ' y tail b = 0 := by
    funext i
    let f : MvPolynomial W R := ∑ j, X (.inr (.inl (i,j))) * rename Sum.inl (tail b j)
    have hf : E₀ f = 0 := by
      have h := congrFun (ht b) i
      simpa only [f,map_sum,map_mul,hn₀,E₀,eval₂Hom_X',x',Sum.elim_inr,Sum.elim_inl,
        mulVec,dotProduct,t,evalFamily,mapFamily,Pi.zero_apply] using h
    have h := hz f hf
    change E f = 0 at h
    simpa only [f,map_sum,map_mul,hn,E,eval₂Hom_X',M',mulVec,dotProduct,
      evalFamily,mapFamily,Pi.zero_apply] using h
  have hkept (k : I) : M' *ᵥ evalFamily ψ' y v k = Pi.single k a' := by
    funext i
    let f : MvPolynomial W R :=
      (∑ j, X (.inr (.inl (i,j))) * rename Sum.inl (v k j)) -
        if i = k then X (.inr (.inr true)) else 0
    have hf : E₀ f = 0 := by
      have h := congrFun (hu k) i
      by_cases h' : i = k <;>
        simpa only [f,h',ite_eq_left,ite_eq_right,reduceIte,map_sub,map_zero,map_sum,map_mul,hn₀,
          E₀,eval₂Hom_X',x',Sum.elim_inr,Sum.elim_inl,mulVec,dotProduct,u,
          evalFamily,mapFamily,Pi.single_apply,sub_eq_zero] using h
    have h := hz f hf
    change E f = 0 at h
    by_cases h' : i = k <;>
      simpa only [f,h',ite_eq_left,ite_eq_right,reduceIte,map_sub,map_zero,map_sum,map_mul,hn,E,
        eval₂Hom_X',M',a',mulVec,dotProduct,evalFamily,mapFamily,Pi.single_apply,sub_eq_zero] using h
  refine ⟨y,fun f hf => ?_,?_⟩
  · exact (hn f).symm ▸ hz (rename Sum.inl f) ((hn₀ f).trans hf)
  · have h := injective_of_cleared_left_inverse (RingHom.id (AlgebraicClosure F))
      (evalFamily ψ' y tail) (evalFamily ψ' y v) ha' M' htail hkept
    exact h

end HilbertQuarter.AlgebraicSpread
