import MeshFiniteBlockPlanes
import MeshBlockChartFirstLayer
import MeshFiniteChartClosure

/-! # Normalized charts from block relations with one reserved ray -/

noncomputable section
open scoped Classical BigOperators TensorProduct Cardinal
namespace HilbertQuarter.Mesh

open Algebra Box ChartRing ChartPoints MatrixChart Jets Monomial CoordinateChart Module MvPolynomial
attribute [local instance] varType

/-- A normalized punctual chart carrying the first-layer properties, together
with its prime evaluation ideal and the dimension of the resulting closure. -/
def FirstLayerChartWithClosure (K J : Type) [Field K] [Fintype J]
    (m d n q D : ℕ) : Prop :=
  ∃ (L : Frame m (Fintype.card J)) (hL : Valid L n),
    let _ := colType L hL
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F)
        (x : Cell L → F) (hx : Normal L n true (ops L x) (generators L x)),
      Parameters.count K x = (D : Cardinal) ∧
      ((D : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) ∧
      ChartFirstLayerConditions (d := d) L (Fintype.equivFin J) hx q ∧
      let P := RingHom.ker ((ChartPoints.points K F L hL true).symm ⟨x,hx⟩).toRingHom
      P.IsPrime ∧ ringKrullDim (ChartRing.Ring K L n true ⧸ P) = (D : WithBot ℕ∞) ∧
      FirstLayerOnClosure K J (d := d) L hL x hx q ∧
      GraphParameterMap K (ChartRing.Ring K L n true ⧸ P) D

private theorem firstLayerChart_addClosure {K J : Type} [Field K] [Fintype J]
    {m d n q D : ℕ}
    (h : ∃ (L : Frame m (Fintype.card J)) (hL : Valid L n),
      let _ := colType L hL
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F)
          (x : Cell L → F) (hx : Normal L n true (ops L x) (generators L x)),
        Parameters.count K x = (D : Cardinal) ∧
        ((D : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true) ∧
        ChartFirstLayerConditions (d := d) L (Fintype.equivFin J) hx q ∧
        FirstLayerOnClosure K J (d := d) L hL x hx q ∧
        GraphParameterMap K (ChartRing.Ring K L n true ⧸ RingHom.ker
          ((ChartPoints.points K F L hL true).symm ⟨x, hx⟩).toRingHom) D) :
    FirstLayerChartWithClosure K J m d n q D := by
  obtain ⟨L,hL,F,hF,hA,x,hN,hcount,hdim,hfirst,hclosure,hmap⟩ := h
  let _ := colType L hL
  let _ : Field F := hF
  let _ : Algebra K F := hA
  obtain ⟨hp, hdim'⟩ := punctualChartClosure_dimension K L hL x hN hcount
  exact ⟨L,hL,F,hF,hA,x,hN,hcount,hdim,hfirst,hp,hdim',hclosure,hmap⟩

variable {K J B : Type} [Field K] [Fintype J] [DecidableEq J] [DecidableEq B]
  [Fintype B] {m d : ℕ} (block : J → B) (exponent : J → Var m →₀ ℕ)
  (hd : ∀ j, (exponent j).degree = d) (p₀ : J) (i i' : Var m)
  (hi : i' ≠ i) (hd₀ : 0 < d) (h₀ : exponent p₀ = Finsupp.single i' d)

local notation "R₀" => MvPolynomial (Var m) K

/-- A half-layer graph avoiding the reserved ray gives a punctual chart
with the first-layer conditions and a prime closure of exact dimension. -/
theorem finiteBlock_generic_chart_first_layer (k t a : ℕ) (hk : 1 ≤ k)
    (hu : ∀ j l, block j = block l → exponent j = exponent l → j = l)
    (hB : 0 < Fintype.card (FirstLayer (Var m) d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer (Var m) d))
    (ha : a ≤ finrank K
      ((RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K)) :
    let n := finrank K (ExtendedBlockRay (F := K) block exponent hd p₀ i i' hi hd₀ h₀
      (k+1) (k+d) t (by omega))-a
    let b := finrank K ((RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K)
    FirstLayerChartWithClosure K J m d n (Fintype.card B) (a*(b-a)) := by
  let H : Type := (RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K
  let M : Type := ExtendedBlockRay (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  let _ : Module.Finite K M := finiteExtendedBlock (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t
  let _ : Module.Finite K H := finiteRetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k
  let R := MvPolynomial (Var m) K
  let p : (J → R) →ₗ[R] M :=
    extendedBlockPresentation (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  let f : H →ₗ[K] M := retainedInclusion (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t
  have hp : Function.Surjective p :=
    extendedBlockPresentation_surjective (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  have hrel (b : B) : p (jetBlockRelation block exponent b) = 0 :=
    extendedBlockPresentation_relation (F := K) block exponent hd p₀ i i' hi hd₀ h₀
      (k+1) (k+d) t (by omega) b
  let cap := max (k+1+d) (1+(k+d+t))
  have hcap (z : R) (hz : z ∈ (idealOfVars (Var m) K)^cap) (x : M) : z • x = 0 :=
    extendedBlockRay_annihilated (F := K) block exponent hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t
      (by omega) z hz x
  have hf : Function.Injective f :=
    retainedInclusion_injective (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t
  have hzero (r : Var m) (z : H) : (X r : R) • f z = 0 := by
    change (X r : R) • retainedInclusion (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t z = 0
    rw [retainedInclusion_apply]
    exact retainedBlockTopInclusion_coord (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t r z
  have ha' : a ≤ finrank K H := ha
  let ρ : M →ₗ[R] BlockJetQuotient (F := K) block exponent hd 1 :=
    extendedBlockFirstLayer (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t
  have hρ (v : J → R₀) : ρ (p v) = blockJetQuotientMap block exponent hd 1 v :=
    extendedBlockFirstLayer_presentation block exponent hd p₀ i i' hi hd₀ h₀ k t v
  have hρzero (z : H) : ρ (f z) = 0 := by
    rw [show f z = retainedInclusion (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k t z from rfl,
      retainedInclusion_apply]
    exact extendedBlockFirstLayer_kills_retained block exponent hd p₀ i i' hi hd₀ h₀ k t hk z
  change FirstLayerChartWithClosure K J m d (finrank K M-a) (Fintype.card B)
    (a*(finrank K H-a))
  exact firstLayerChart_addClosure (m := m) (d := d) (n := finrank K M-a)
    (q := Fintype.card B) (D := a*(finrank K H-a))
    (blockGraphChart_first_layer K (H := H) (M := M) (J := J) (B := B)
      (m := m) (d := d) (a := a) block exponent hd hu p hp hrel cap hcap
      f hf hzero ha' ρ hρ hρzero hB hcard)

end HilbertQuarter.Mesh
