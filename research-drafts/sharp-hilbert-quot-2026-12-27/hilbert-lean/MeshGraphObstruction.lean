import MeshPolynomialModule
import MeshFreeQuotientObstruction

/-! # Block obstructions survive normalization and scalar extension -/

noncomputable section
open scoped Classical TensorProduct BigOperators
namespace HilbertQuarter.Mesh
open Box ChartRing ChartPoints MatrixChart Jets Module Monomial MvPolynomial Finset
attribute [local instance] varType

variable {K F M I B : Type} [Field K] [Field F] [Algebra K F] [AddCommGroup M] [Module K M]
  [Fintype I] [DecidableEq I] [DecidableEq B] {m e n d : ℕ}
local notation "R₀" => MvPolynomial (Var m) K
local notation "R₁" => MvPolynomial (Var m) F
variable [Module (MvPolynomial (Var m) K) M] [IsScalarTower K (MvPolynomial (Var m) K) M]

/-- If a normalized quotient of a scalar extension retains the block
relations, no map to the scalar depth-`d+1` jet that preserves the coordinate
actions can be surjective. -/
theorem normalized_block_no_scalar_quotient
    (E : I ≃ Fin e) (q : (I → R₀) →ₗ[R₀] M)
    (part : I → B) (α : I → Var m →₀ ℕ)
    (_hdegree : ∀ j, (α j).degree = d)
    (_hunique : ∀ j k, part j = part k → α j = α k → j = k)
    (_hrel : ∀ b, q (jetBlockRelation part α b) = 0)
    {L : Frame m e} [Finite (Col L)] {x : Cell L → F}
    (_hx : Normal L n true (ops L x) (generators L x))
    (R : (F ⊗[K] M) →ₗ[F] Space L F)
    (_hR : ∀ i z, R ((moduleCoordinates K M m i).baseChange F z) = ops L x i (R z))
    (_hG : ∀ j, R ((1:F) ⊗ₜ[K] moduleGenerators E q j) = generators L x j)
    (f : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1))
    (_hf : ∀ i z, f (ops L x i z) = (X i : R₁) • f z) : ¬ Function.Surjective f := by
  let O := JetAlgebra F (Var m) (d+1)
  let η : M →ₗ[K] F ⊗[K] M := TensorProduct.mk K F M 1
  let r := ((f.comp R).restrictScalars K).comp η
  have hrX (i : Var m) (y : M) : r ((X i : R₀) • y) = (X i : R₁) • r y := by
    have ht : (moduleCoordinates K M m i).baseChange F (η y) = η (moduleCoordinates K M m i y) := rfl
    change f (R (η (moduleCoordinates K M m i y))) = _
    rw [← ht, _hR, _hf]
    rfl
  have hr (p : R₀) (y : M) : r (p • y) = (MvPolynomial.map (algebraMap K F) p) • r y := by
    induction p using MvPolynomial.induction_on generalizing y with
    | C c =>
      rw [MvPolynomial.map_C,← MvPolynomial.algebraMap_eq,← MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_smul R₀,IsScalarTower.algebraMap_smul R₁,
        IsScalarTower.algebraMap_smul F,map_smul]
    | add p q hp hq => rw [add_smul,map_add,map_add,add_smul,hp,hq]
    | mul_X p i hp => rw [mul_smul,map_mul,mul_smul,MvPolynomial.map_X,hp,hrX]
  let z (j : I) : O := r (q (Pi.single j 1))
  have hz (b : B) : ∑ j ∈ univ.filter (fun j => part j = b), (monomial (α j) 1 : R₁) • z j = 0 := by
    have h := congrArg r (_hrel b)
    change r (q (jetBlockRelation part α b)) = r 0 at h
    simpa only [jetBlockRelation,map_sum,map_smul,map_zero,hr,map_monomial,map_one,z] using h
  have hg (j : Fin e) : jetConstant d (f (generators L x j)) = 0 := by
    have h := jet_block_value_residue part α z _hdegree _hunique hz (E.symm j)
    have hzj : z (E.symm j) = f (R (η (moduleGenerators E q j))) := by
      simp only [z,r,LinearMap.comp_apply,LinearMap.coe_restrictScalars,moduleGenerators]
      refine congrArg (fun t : I → R₀ => f (R (η (q t)))) ?_
      funext i
      by_cases hi : i = E.symm j <;> simp [hi]
    rw [hzj,show R (η (moduleGenerators E q j)) = generators L x j from _hG j] at h
    exact h
  have hword (j : Fin e) (w : List (Var m)) :
      jetConstant d (f (applyWord (ops L x) (generators L x j) w)) = 0 := by
    induction w with
    | nil => exact hg j
    | cons i w ih =>
      rw [applyWord, _hf]
      change jetConstant d (Ideal.Quotient.mk _ (X i) * f (applyWord (ops L x) (generators L x j) w)) = 0
      rw [map_mul,ih,mul_zero]
  have hconstant (c : F) (w : O) : jetConstant d (c • w) = c*jetConstant d w := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective w
    change MvPolynomial.constantCoeff (c • p) = c*MvPolynomial.constantCoeff p
    exact MvPolynomial.constantCoeff_smul c p
  let W : Submodule F (Space L F) :=
    { carrier := {z | jetConstant d (f z) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change jetConstant d (f (a+b)) = 0
        rw [map_add,map_add,show jetConstant d (f a) = 0 from ha,show jetConstant d (f b) = 0 from hb,add_zero]
      smul_mem' := by
        intro c a ha
        change jetConstant d (f (c • a)) = 0
        rw [map_smul,hconstant,show jetConstant d (f a) = 0 from ha,mul_zero] }
  have hW : W = ⊤ := by
    apply top_unique
    rw [← (ChartPoints.basis L F).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change jetConstant d (f (ChartPoints.basis L F a)) = 0
    rw [← _hx.2.1 a]
    exact hword a.val.2 (word a.val.1)
  intro hsurj
  obtain ⟨y,hy⟩ := hsurj 1
  have hm : y ∈ W := hW.symm ▸ Submodule.mem_top
  change jetConstant d (f y) = 0 at hm
  rw [hy,map_one] at hm
  exact one_ne_zero hm

end HilbertQuarter.Mesh

namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Jets Monomial Module
attribute [local instance] varType

variable {F : Type} [Field F] {m e n : ℕ} (L : Frame m e) [Finite (Col L)]
  {x : Cell L → F} {p : Bool} (hx : Normal L n p (ops L x) (generators L x))

/-- The polynomial module presented by the actual normalized commuting
matrices. -/
abbrev chartPolynomialModule : Module (MvPolynomial (Var m) F) (Space L F) :=
  Module.compHom (Space L F) (PolyModule.rep (ops L x) hx.1).toRingHom

theorem chartPolynomialModule_scalarTower :
    let _ := chartPolynomialModule L hx
    IsScalarTower F (MvPolynomial (Var m) F) (Space L F) := by
  let _ := chartPolynomialModule L hx
  apply IsScalarTower.of_algebraMap_smul
  intro c y
  change PolyModule.rep (ops L x) hx.1 (algebraMap F _ c) y = c • y
  rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,one_apply_eq_self]

/-- Coordinate-equivariant obstruction statements apply to literal
polynomial-linear maps of the normalized quotient. -/
theorem chartPolynomialModule_no_surjection (d : ℕ)
    (_h : ∀ f : Space L F →ₗ[F] JetAlgebra F (Var m) d,
      (∀ i z, f (ops L x i z) = (MvPolynomial.X i : MvPolynomial (Var m) F) • f z) →
        ¬ Function.Surjective f) :
    let _ := chartPolynomialModule L hx
    ∀ f : Space L F →ₗ[MvPolynomial (Var m) F] JetAlgebra F (Var m) d, ¬ Function.Surjective f := by
  let _ := chartPolynomialModule L hx
  let _ := chartPolynomialModule_scalarTower L hx
  change ∀ f : Space L F →ₗ[MvPolynomial (Var m) F] JetAlgebra F (Var m) d, ¬ Function.Surjective f
  intro f
  apply _h (f.restrictScalars F)
  intro i z
  have h := f.map_smul (MvPolynomial.X i : MvPolynomial (Var m) F) z
  change f (PolyModule.rep (ops L x) hx.1 (MvPolynomial.X i) z) = (MvPolynomial.X i : MvPolynomial (Var m) F) • f z at h
  rw [PolyModule.rep_X] at h
  exact h

end HilbertQuarter.Box
