import ParameterField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rational reconstruction and independent support parameter budgets

An invertible change of basis defined over a subfield has its inverse
over the same subfield. The parameter count of finite recorded families
is at most the sum of their separate counts.
-/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Parameters Matrix Module

section Inverse

variable {K F A B : Type} [Field K] [Field F] [Algebra K F] [Fintype A] [Fintype B]

/-- A normalized word basis can be recomputed from recorded local charts
over their common field of definition, including its inverse. -/
theorem inverse_entries (E : IntermediateField K F)
    (g : (A → F) ≃ₗ[F] (B → F))
    (hg : ∀ a b, g (Pi.basisFun F A a) b ∈ E)
    (v : B → F) (hv : ∀ b, v b ∈ E) (a : A) : g.symm v a ∈ E := by
  have hcard : Fintype.card A = Fintype.card B := by simpa using g.finrank_eq
  let e : A ≃ B := Fintype.equivOfCardEq hcard
  let g' := g.trans (LinearEquiv.funCongrLeft F F e)
  let C : Matrix A A E := Matrix.of fun i j => ⟨g (Pi.basisFun F A j) (e i), hg j (e i)⟩
  let f : E →+* F := E.subtype
  let M := C.map f
  have hm : M.mulVecLin = g'.toLinearMap := by
    apply (Pi.basisFun F A).ext
    intro j
    rw [Pi.basisFun_apply, mulVecLin_apply, mulVec_single_one]
    rfl
  have hMi : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [hm]
    exact g'.injective
  have hMd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hMi)
  have hCd : IsUnit C.det := isUnit_iff_ne_zero.mpr fun hzero =>
    hMd.ne_zero (by rw [show M.det = f C.det from (f.map_det C).symm, hzero, map_zero])
  let v' : A → E := fun i => ⟨v (e i), hv (e i)⟩
  let pre : A → E := C⁻¹ *ᵥ v'
  have hsolve : (fun i => (pre i : F)) = g.symm v := by
    apply hMi
    funext i
    change (M *ᵥ (f ∘ pre)) i = M.mulVecLin (g.symm v) i
    rw [hm, ← RingHom.map_mulVec f C pre]
    change f ((C *ᵥ (C⁻¹ *ᵥ v')) i) = g (g.symm v) (e i)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hCd, Matrix.one_mulVec,
      LinearEquiv.apply_symm_apply]
    rfl
  exact congrFun hsolve a ▸ (pre a).property

end Inverse

section Family

variable {K F I : Type} [Field K] [Field F] [Algebra K F] {J : I → Type}

private theorem count_finset_family (s : Finset I) (x : (i : I) → J i → F) :
    count K (fun z : (i : ↥s) × J i.val => x z.1 z.2) ≤ ∑ i ∈ s, count K (x i) := by
  induction s using Finset.induction_on with
  | empty =>
    let : IsEmpty ((i : ↥(∅ : Finset I)) × J i.val) :=
      ⟨fun z => Finset.notMem_empty _ z.1.property⟩
    have hc := Parameters.bound K (fun z : (i : ↥(∅ : Finset I)) × J i.val => x z.1 z.2)
    simpa using hc
  | insert i s hi ih =>
    let y (z : (j : ↥s) × J j.val) := x z.1 z.2
    have h : count K (fun z : (j : ↥(insert i s)) × J j.val => x z.1 z.2) ≤
        count K (Sum.elim (x i) y) := by
      apply Parameters.rational
      rintro ⟨⟨j, hj⟩, a⟩
      rcases Finset.mem_insert.mp hj with he | hjs
      · subst j
        exact merge_left K (x i) y a
      · exact merge_right K (x i) y ⟨⟨j, hjs⟩, a⟩
    exact h.trans ((merge_le K (x i) y).trans (by
      rw [Finset.sum_insert hi]
      exact add_le_add le_rfl ih))

theorem count_family [Fintype I] (x : (i : I) → J i → F) :
    count K (fun z : (i : I) × J i => x z.1 z.2) ≤ ∑ i, count K (x i) := by
  refine (Parameters.rational (y := fun z : (i : ↥(Finset.univ : Finset I)) × J i.val => x z.1 z.2)
    ?_).trans (count_finset_family Finset.univ x)
  rintro ⟨i, j⟩
  exact Parameters.mem K (fun z : (i : ↥(Finset.univ : Finset I)) × J i.val => x z.1 z.2)
    ⟨⟨i, Finset.mem_univ _⟩, j⟩

end Family

end HilbertQuarter.MeshSupport
