import MeshFiniteBlockPlanes
import MeshBlockGraphClosureComparison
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

/-- Forgetting the comparison diagram recovers the original closure statement. -/
theorem FirstLayerChartWithGraphClosure.toFirstLayerChartWithClosure
    {K J : Type} [Field K] [Fintype J] {m d n b a cap q D : ℕ}
    (hD : D = a*(b-a))
    (h : FirstLayerChartWithGraphClosure K J m d n b a cap q D) :
    FirstLayerChartWithClosure K J m d n q D := by
  unfold FirstLayerChartWithGraphClosure at h
  obtain ⟨_, L, ev, hcount, hdim, hfirst, hclosure, hp, hdim', _, s, hs, j, hj, _⟩ := h
  let F := GraphField K (Fin a) (Fin (b-a))
  let x := ChartPoints.points K F L.L L.h true ev
  have he : (ChartPoints.points K F L.L L.h true).symm ⟨x.val, x.property⟩ = ev :=
    (ChartPoints.points K F L.L L.h true).symm_apply_apply ev
  refine ⟨L.L, L.h, F, inferInstance, inferInstance, x.val, x.property,
    hcount, hdim, hfirst, ?_, ?_, hclosure, ?_⟩
  · rw [he]
    exact hp
  · rw [he]
    exact hdim'
  · rw [he]
    exact ⟨Fin a × Fin (b-a), inferInstance, by rw [Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, hD], s, hs, j, hj⟩

variable {K J B : Type} [Field K] [Fintype J] [DecidableEq J] [DecidableEq B]
  [Fintype B] {m d : ℕ} (block : J → B) (exponent : J → Var m →₀ ℕ)
  (hd : ∀ j, (exponent j).degree = d) (p₀ : J) (i i' : Var m)
  (hi : i' ≠ i) (hd₀ : 0 < d) (h₀ : exponent p₀ = Finsupp.single i' d)

local notation "R₀" => MvPolynomial (Var m) K

set_option maxHeartbeats 800000 in
/-- The reserved-ray block presentation gives the normalized chart closure
and the agreement of its parameter map with the Grassmannian graph. -/
theorem finiteBlock_generic_chart_with_graphClosure (k t a : ℕ) (hk : 1 ≤ k)
    (hu : ∀ j l, block j = block l → exponent j = exponent l → j = l)
    (hB : 0 < Fintype.card (FirstLayer (Var m) d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer (Var m) d))
    (ha : a ≤ finrank K
      ((RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K)) :
    let n := finrank K (ExtendedBlockRay (F := K) block exponent hd p₀ i i' hi hd₀ h₀
      (k+1) (k+d) t (by omega))-a
    let b := finrank K ((RetainedBlockTop (F := K) block exponent hd p₀ i i' hi hd₀ h₀ k).restrictScalars K)
    let cap := max (k+1+d) (1+(k+d+t))
    FirstLayerChartWithGraphClosure K J m d n b a cap (Fintype.card B) (a*(b-a)) := by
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
  change FirstLayerChartWithGraphClosure K J m d (finrank K M-a) (finrank K H) a cap
    (Fintype.card B) (a*(finrank K H-a))
  exact blockGraphChart_first_layer_agrees_on_graph K (H := H) (M := M) (J := J) (B := B)
    (m := m) (d := d) (a := a) block exponent hd hu p hp hrel cap hcap
    f hf hzero ha' ρ hρ hρzero hB hcard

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
  exact (finiteBlock_generic_chart_with_graphClosure block exponent hd p₀ i i' hi hd₀ h₀
    k t a hk hu hB hcard ha).toFirstLayerChartWithClosure rfl

end HilbertQuarter.Mesh
