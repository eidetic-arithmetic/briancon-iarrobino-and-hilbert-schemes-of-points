import QuotClosedAtlas
import QuotFunctor

/-! # Quot equations for a polynomial presentation of the ambient algebra -/
noncomputable section
open scoped Classical
namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor MvPolynomial

section Evaluation
variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] {m e n : ℕ}
  (i : Index m e n) (f : R i K false →ₐ[K] A)

abbrev morphEntries := (points K A i.L i.h false f).val

/-- The equation asserting that one defining polynomial annihilates one
generator of the actual quotient. -/
def generatorRelation (g : Pol K m) (j : Fin e) : Space i.L A :=
  let x := morphEntries i f
  let h := (points K A i.L i.h false f).property.1
  PolyModule.rep (ops i.L x) h (MvPolynomial.map (algebraMap K A) g)
    (generators i.L x j)

private theorem map_ops (k : A →ₐ[K] B) (j : Var m) (v : Space i.L A) :
    k ∘ ops i.L (morphEntries i f) j v =
      ops i.L (morphEntries i (k.comp f)) j (k ∘ v) := by
  ext a
  simp only [Function.comp_apply,ops,Module.Basis.constr_apply_fintype,
    Pi.basisFun_equivFun,LinearEquiv.refl_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,map_sum,map_mul]
  rfl

theorem generatorRelation_map (k : A →ₐ[K] B) (g : Pol K m) (j : Fin e) :
    k ∘ generatorRelation i f g j = generatorRelation i (k.comp f) g j := by
  let x := morphEntries i f
  let y := morphEntries i (k.comp f)
  let hx := (points K A i.L i.h false f).property.1
  let hy := (points K B i.L i.h false (k.comp f)).property.1
  have hrep (v : Space i.L A) : k ∘ PolyModule.rep (ops i.L x) hx
      (MvPolynomial.map (algebraMap K A) g) v =
      PolyModule.rep (ops i.L y) hy (MvPolynomial.map (algebraMap K B) g) (k ∘ v) := by
    induction g using MvPolynomial.induction_on generalizing v with
    | C a =>
      ext c
      rw [MvPolynomial.map_C,MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      change k (algebraMap K A a * v c) = algebraMap K B a * k (v c)
      rw [map_mul,k.commutes]
    | add p q hp hq =>
      ext c
      simp only [map_add,LinearMap.add_apply,Pi.add_apply,Function.comp_apply]
      have hp' := congrFun (hp v) c
      have hq' := congrFun (hq v) c
      dsimp only [Function.comp_apply] at hp' hq'
      rw [hp',hq']
    | mul_X p j hp =>
      simp only [map_mul,MvPolynomial.map_X,mul_apply_eq_comp,PolyModule.rep_X]
      rw [hp, ← map_ops i f k j v]
  exact hrep (generators i.L x j)

end Evaluation

section Constraint

variable {K : Type} [Field K] {m e n : ℕ}
    (i : Index m e n) (J : Ideal (Pol K m))

def relationIdeal : Ideal (R i K false) :=
  Ideal.span {a | ∃ (g : Pol K m), g ∈ J ∧ ∃ (j : Fin e) (b : Col i.L),
    generatorRelation i (AlgHom.id K (R i K false)) g j b = a}

theorem relationIdeal_alg {A : Type} [CommRing A] [Algebra K A] (f : R i K false →ₐ[K] A) :
    relationIdeal i J ≤ RingHom.ker f.toRingHom ↔
    ∀ g ∈ J, ∀ j : Fin e, generatorRelation i f g j = 0 := by
  rw [relationIdeal,Ideal.span_le]
  have h (g : Pol K m) (j : Fin e) (b : Col i.L) :
      f (generatorRelation i (AlgHom.id K (R i K false)) g j b) =
        generatorRelation i f g j b := by
    simpa only [AlgHom.comp_id,Function.comp_apply] using
      congrFun (generatorRelation_map i (AlgHom.id K (R i K false)) f g j) b
  constructor
  · intro hf g hg j
    funext b
    rw [← h]
    exact hf ⟨g,hg,j,b,rfl⟩
  · rintro hf _ ⟨g,hg,j,b,rfl⟩
    change f _ = 0
    rw [h,hf g hg j]
    rfl

theorem relationIdeal_kernel {A : Type} [CommRing A] (f : R i K false →+* A) :
    relationIdeal i J ≤ RingHom.ker f ↔
    ∀ g ∈ J, ∀ j : Fin e,
      MvPolynomial.map (image i f).1 g • PolyModule.gen A m e j ∈ (image i f).2 := by
  let _ : Algebra K A := (image i f).1.toAlgebra
  let f' : R i K false →ₐ[K] A := ⟨f,fun _ => rfl⟩
  change (relationIdeal i J ≤ RingHom.ker f'.toRingHom) ↔
    ∀ g ∈ J, ∀ j : Fin e,
      MvPolynomial.map (image i f'.toRingHom).1 g • PolyModule.gen A m e j ∈ (image i f'.toRingHom).2
  rw [relationIdeal_alg,image_alg]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  apply forall_congr'
  intro j
  let x := morphEntries i f'
  let h := (points K A i.L i.h false f').property.1
  change generatorRelation i f' g j = 0 ↔
    PolyModule.read (ops i.L x) h (generators i.L x)
      (MvPolynomial.map (algebraMap K A) g • PolyModule.gen A m e j) = 0
  rw [PolyModule.read_smul]
  have hr : PolyModule.read (ops i.L x) h (generators i.L x) (PolyModule.gen A m e j) =
      generators i.L x j := PolyModule.read_vector _ _ _ j []
  rw [hr]
  rfl

/-- The closed Quot conditions attached to an ideal of the ambient
polynomial algebra agree on every chart overlap. -/
def presentedConditions : ClosedConditions K m e n where
  ideal i := relationIdeal i J
  agrees a b h := by
    rw [relationIdeal_kernel, relationIdeal_kernel]
    unfold QuotScheme.data at h
    rw [h]

end Constraint

end HilbertQuarter.QuotScheme
