import MeshFiniteBlockInitial
import NormalizedBlockObstruction

/-! # First relations of a normalized punctual chart -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.Mesh
open Box ChartPoints ChartRing Jets MatrixChart Module Monomial MvPolynomial
attribute [local instance] varType

variable {F J B : Type} [Field F] [Fintype J] [Fintype B]
  {m e n d : ℕ} (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
  (hx : Normal L n true (ops L x) (generators L x))
  (E : J ≃ Fin e) (block : J → B) (exponent : J → Var m →₀ ℕ)
  (hd : ∀ j, (exponent j).degree = d)

local notation "R" => MvPolynomial (Var m) F
local notation "Q₁" => BlockJetQuotient (F := F) block exponent hd 1

def chartMarkedPresentation :
    let _ := chartPolynomialModule L hx
    (J → R) →ₗ[R] Space L F :=
  let _ := chartPolynomialModule L hx
  Fintype.linearCombination R (fun j => generators L x (E j))

theorem chartMarkedPresentation_generator [DecidableEq J] (j : J) :
    let _ := chartPolynomialModule L hx
    chartMarkedPresentation L hx E (Pi.single j 1) = generators L x (E j) := by
  let _ := chartPolynomialModule L hx
  rw [chartMarkedPresentation, Fintype.linearCombination_apply_single, one_smul]

theorem chartMarkedPresentation_surjective :
    let _ := chartPolynomialModule L hx
    Function.Surjective (chartMarkedPresentation L hx E) := by
  let _ := chartPolynomialModule L hx
  let _ := chartPolynomialModule_scalarTower L hx
  let q := chartMarkedPresentation L hx E
  have hX (i : Var m) (z : Space L F) : (X i : R) • z = ops L x i z :=
    DFunLike.congr_fun (PolyModule.rep_X (ops L x) hx.1 i) z
  have hqgen := chartMarkedPresentation_generator L hx E
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro y _
  suffices htop : (LinearMap.range q).restrictScalars F = ⊤ by
    change y ∈ (LinearMap.range q).restrictScalars F
    rw [htop]
    exact Submodule.mem_top
  apply top_unique
  rw [← (ChartPoints.basis L F).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  rw [← hx.2.1 a]
  change applyWord (ops L x) (generators L x a.val.2) (word a.val.1) ∈ LinearMap.range q
  generalize word a.val.1 = w
  induction w with
  | nil =>
    refine ⟨Pi.single (E.symm a.val.2) 1, ?_⟩
    simpa only [q, applyWord, Equiv.apply_symm_apply] using hqgen (E.symm a.val.2)
  | cons i w ih =>
    rw [applyWord, ← hX]
    exact (LinearMap.range q).smul_mem _ ih

/-- The lower-layer map and the scalar-jet obstruction on the same
normalized chart determine the exact first relation dimension. -/
theorem normalized_chart_first_layer_of_polynomial_obstruction
    (Q : Space L F →ₗ[F] Q₁) (hQ : Function.Surjective Q)
    (hcoord : ∀ i z, Q (ops L x i z) = (X i : R) • Q z)
    (hgen : ∀ j, Q (generators L x (E j)) = blockJetQuotientMap block exponent hd 1 (Pi.single j 1))
    (hfail : let _ := chartPolynomialModule L hx
      ∀ f : Space L F →ₗ[R] JetAlgebra F (Var m) (d+1), ¬ Function.Surjective f)
    (hB : 0 < Fintype.card (FirstLayer (Var m) d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer (Var m) d)) :
    let _ := chartPolynomialModule L hx
    ∃ q : (J → R) →ₗ[R] Space L F,
      Function.Surjective q ∧ (∀ j, q (Pi.single j 1) = generators L x (E j)) ∧
      finrank F (firstRelationSpace d (LinearMap.ker q)) = Fintype.card B ∧
      (∃ f : Space L F →ₗ[R] (J → JetAlgebra F (Var m) d), Function.Surjective f) ∧
      (∀ f : Space L F →ₗ[R] JetAlgebra F (Var m) (d+1), ¬ Function.Surjective f) := by
  let _ := chartPolynomialModule L hx
  let _ := chartPolynomialModule_scalarTower L hx
  have hX (i : Var m) (z : Space L F) : (X i : R) • z = ops L x i z :=
    DFunLike.congr_fun (PolyModule.rep_X (ops L x) hx.1 i) z
  let q := chartMarkedPresentation L hx E
  have hqgen := chartMarkedPresentation_generator L hx E
  have hq := chartMarkedPresentation_surjective L hx E
  let P : Space L F →ₗ[R] Q₁ :=
    { toFun := Q
      map_add' := Q.map_add
      map_smul' := by
        intro r z
        change Q (r • z) = r • Q z
        induction r using MvPolynomial.induction_on generalizing z with
        | C c =>
          rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul R,
            IsScalarTower.algebraMap_smul R, map_smul]
        | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
        | mul_X a i ha => rw [mul_smul, mul_smul, ha, hX, hcoord] }
  have hP : Function.Surjective P := hQ
  have hcomp : P.comp q = blockJetQuotientMap block exponent hd 1 := by
    apply (Pi.basisFun R J).ext
    intro j
    rw [Pi.basisFun_apply, LinearMap.comp_apply, hqgen]
    exact hgen j
  have hcompat : LinearMap.ker q ≤ LinearMap.ker (blockJetQuotientMap block exponent hd 1) := by
    rw [← hcomp]
    exact LinearMap.ker_le_ker_comp _ _
  have hblocked' (f : ((J → R) ⧸ LinearMap.ker q) →ₗ[R] JetAlgebra F (Var m) (d+1)) :
      ¬ Function.Surjective f := by
    intro hf
    let U := q.quotKerEquivOfSurjective hq
    exact hfail (f.comp U.symm.toLinearMap) (hf.comp U.symm.surjective)
  obtain ⟨free, hfree⟩ := blockFirstLayer_free (F := F) block exponent hd
  exact ⟨q, hq, hqgen, blockFirstLayer_finrank_eq_of_compatible block exponent hd _
    hcompat hblocked' hB hcard, ⟨free.comp P, hfree.comp hP⟩, hfail⟩


theorem normalized_chart_first_layer
    (Q : Space L F →ₗ[F] Q₁) (hQ : Function.Surjective Q)
    (hcoord : ∀ i z, Q (ops L x i z) = (X i : R) • Q z)
    (hgen : ∀ j, Q (generators L x (E j)) = blockJetQuotientMap block exponent hd 1 (Pi.single j 1))
    (hfail : ∀ f : Space L F →ₗ[F] JetAlgebra F (Var m) (d+1),
      (∀ i z, f (ops L x i z) = (X i : R) • f z) → ¬ Function.Surjective f)
    (hB : 0 < Fintype.card (FirstLayer (Var m) d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer (Var m) d)) :
    let _ := chartPolynomialModule L hx
    ∃ q : (J → R) →ₗ[R] Space L F,
      Function.Surjective q ∧ (∀ j, q (Pi.single j 1) = generators L x (E j)) ∧
      finrank F (firstRelationSpace d (LinearMap.ker q)) = Fintype.card B ∧
      (∃ f : Space L F →ₗ[R] (J → JetAlgebra F (Var m) d), Function.Surjective f) ∧
      (∀ f : Space L F →ₗ[R] JetAlgebra F (Var m) (d+1), ¬ Function.Surjective f) :=
  normalized_chart_first_layer_of_polynomial_obstruction L hx E block exponent hd Q hQ hcoord hgen
    (chartPolynomialModule_no_surjection L hx (d+1) hfail) hB hcard

end HilbertQuarter.Mesh
