import MeshBlockChartFirstLayer
import MeshFiniteChartClosure
import MeshGraphClosureComparison

/-! # Comparing the marked block graph chart with the retained-plane family -/

noncomputable section
open scoped Classical TensorProduct Cardinal
open AlgebraicGeometry CategoryTheory Module MvPolynomial

namespace HilbertQuarter.Mesh
open AffineTest Box ChartRing ChartPoints Jets MatrixChart Monomial Overlap PolyModule QuotFunctor QuotScheme
attribute [local instance] varType

/-- A punctual chart closure and the agreement of its principal-open
parameter map with the Grassmannian graph restriction. -/
@[irreducible] def FirstLayerChartWithGraphClosure (K J : Type) [Field K] [Fintype J]
    (m d n b a cap q₀ D₀ : ℕ) : Prop :=
    let V := Fin (b-a)
    let q := Fintype.card V
    let S := MvPolynomial (Fin a × V) K
    let F := FractionRing S
    ∃ C : Fin a ⊕ V ≃ Fin b,
    let basis := (Pi.basisFun K (Fin b)).reindex C.symm
    let I := (idealOfVars (Var m) K)^cap
    let D := presentedConditions (e := Fintype.card J) (n := n) I
    ∃ L : Index m (Fintype.card J) n, ∃ ev : R L K true →ₐ[K] F,
      let x := ChartPoints.points K F L.L L.h true ev
      Parameters.count K x.val = (D₀ : Cardinal) ∧
      ((D₀ : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R L K true) ∧
      ChartFirstLayerConditions (d := d) L.L (Fintype.equivFin J) x.property q₀ ∧
      FirstLayerOnClosure K J (d := d) L.L L.h x.val x.property q₀ ∧
      let P := RingHom.ker ev.toRingHom
      P.IsPrime ∧ ringKrullDim (R L K true ⧸ P) = (D₀ : WithBot ℕ∞) ∧
      ∃ χ : PresentedChart L I →ₐ[K] (R L K true ⧸ P), ∃ s : S, s ≠ 0 ∧
        ∃ j : (R L K true ⧸ P) →ₐ[K] Localization.Away s,
          DenseRange (spec (A := R L K true ⧸ P) (B := Localization.Away s) j.toRingHom) ∧
          ∃ G : grassmannianScheme K b q ⟶ D.cutScheme,
            G ≫ D.cutBase = grassmannianBase K b q ∧ Mono G ∧
            let g : AffinePresentedPoints (A := Localization.Away s)
                (e := b) (n := q) (grassmannianIdeal K) := grassmannianAffineEquiv.symm
              (graphGrassmannianPoint (basis.baseChange (Localization.Away s))
                (algebraMap S (Localization.Away s) ∘ MvPolynomial.X))
            g.val ≫ G = spec (A := R L K true ⧸ P) (B := Localization.Away s) j.toRingHom ≫ presentedChartMap (A := R L K true ⧸ P) I L χ

set_option maxHeartbeats 1800000 in
/-- The graph restriction of the retained-plane scheme map agrees with
the prime closure of the normalized block chart on a principal parameter
open. The graph splitting and the presentation are the ones used by the
first-layer theorem. -/
theorem blockGraphChart_first_layer_agrees_on_graph (K : Type) [Field K]
    {H M J B : Type} {m d a : ℕ}
    [AddCommGroup H] [Module K H] [Module.Finite K H]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
    [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
    (block : J → B) (exp : J → Var m →₀ ℕ)
    (hd : ∀ j, (exp j).degree = d)
    (hu : ∀ j l, block j = block l → exp j = exp l → j = l)
    (p : (J → Pol K m) →ₗ[Pol K m] M) (hp : Function.Surjective p)
    (hrel : ∀ b, p (jetBlockRelation block exp b) = 0)
    (cap : ℕ) (hcap : ∀ z ∈ (idealOfVars (Var m) K)^cap, ∀ x : M, z • x = 0)
    (f : H →ₗ[K] M) (hf : Function.Injective f)
    (hzero : ∀ r : Var m, ∀ z : H, (X r : Pol K m) • f z = 0)
    (ha : a ≤ finrank K H)
    (ρ : M →ₗ[Pol K m] BlockJetQuotient (F := K) block exp hd 1)
    (hρ : ∀ v, ρ (p v) = blockJetQuotientMap block exp hd 1 v)
    (hρzero : ∀ z, ρ (f z) = 0)
    (hB : 0 < Fintype.card (FirstLayer (Var m) d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer (Var m) d)) :
    let b := finrank K H
    FirstLayerChartWithGraphClosure K J m d (finrank K M-a) b a cap
      (Fintype.card B) (a*(b-a)) := by
  let b := finrank K H
  let V := Fin (b-a)
  let q := Fintype.card V
  let n := q + (finrank K M - finrank K (Fin b → K))
  let S := MvPolynomial (Fin a × V) K
  let F := FractionRing S
  let I := (idealOfVars (Var m) K)^cap
  let C : Fin a ⊕ V ≃ Fin b :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le ha))
  let basis := (Pi.basisFun K (Fin b)).reindex C.symm
  have hHM : b ≤ finrank K M := LinearMap.finrank_le_finrank_of_injective hf
  have hfins : finrank K (Fin b → K) = b := by rw [finrank_pi, Fintype.card_fin]
  have hn : n = finrank K M-a := by
    change Fintype.card (Fin (b-a)) + (finrank K M - finrank K (Fin b → K)) = finrank K M-a
    rw [Fintype.card_fin, hfins]
    change a ≤ b at ha
    omega
  let E := Fintype.equivFin J
  let reindex : (Fin (Fintype.card J) → Pol K m) →ₗ[Pol K m] (J → Pol K m) :=
    LinearMap.pi fun j => LinearMap.proj (E j)
  let π := p.comp reindex
  have hπ : Function.Surjective π := by
    apply hp.comp
    intro w
    exact ⟨w ∘ E.symm, funext fun j => congrArg w (E.symm_apply_apply j)⟩
  let ψ : (Fin b → K) ≃ₗ[K] H := (finBasis K H).equivFun.symm
  let i := f.comp ψ.toLinearMap
  have hi : Function.Injective i := hf.comp ψ.injective
  have hz (j : Var m) : (moduleCoordinates K M m j).comp i = 0 := by
    apply LinearMap.ext
    intro z
    exact hzero j (ψ z)
  have hbasis (z : Fin a ⊕ V) : i (basis z) = f (finBasis K H (C z)) := by
    have he (j : Fin b) : ψ (Pi.single j 1) = finBasis K H j := by
      change (finBasis K H).equivFun.symm (Pi.single j 1) = _
      rw [Basis.equivFun_symm_apply, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, one_smul]
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, zero_smul]
      · simp
    change f (ψ (basis z)) = _
    rw [show basis z = Pi.single (C z) 1 from by
      simp only [basis, Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply], he]
  obtain ⟨L, hL, x, hx, hker, hcount, hdim, hfirst, hclosed, _⟩ :=
    blockGraphChart_first_layer_with_kernel K block exp hd hu p hp hrel cap hcap
      f hf hzero ha ρ hρ hρzero hB hcard
  let _ := colType L hL
  let L' : Index m (Fintype.card J) n := ⟨L, hn.symm ▸ hL⟩
  have hx' : Normal L n true (ops L x) (generators L x) := hn.symm ▸ hx
  let ev : R L' K true →ₐ[K] F := (ChartPoints.points K F L L'.h true).symm ⟨x, hx'⟩
  have he : ChartPoints.points K F L L'.h true ev = ⟨x, hx'⟩ :=
    (ChartPoints.points K F L L'.h true).apply_symm_apply _
  have hconditions (n' : ℕ) (e : finrank K M-a = n') :
      let hL' := Eq.mp (congrArg (Valid L) e) hL
      let hx' := Eq.mp (congrArg (fun r => Normal L r true (ops L x) (generators L x)) e) hx
      ChartFirstLayerConditions (d := d) L (Fintype.equivFin J) hx' (Fintype.card B) ∧
      FirstLayerOnClosure K J (d := d) L hL' x hx' (Fintype.card B) := by
    subst n'
    exact ⟨hfirst, hclosed⟩
  obtain ⟨hfirst', hclosed'⟩ := hconditions n hn.symm
  obtain ⟨hprime, hclosureDim⟩ := punctualChartClosure_dimension K L L'.h x hx' hcount
  have hdim' : ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R L' K true) := by
    change ((a*(b-a) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n true)
    rw [hn]
    exact hdim
  have hkernel : (QuotFunctor.represents L'.L K F L'.h true ev).val.restrictScalars F =
      (coefficientGraphSpan (fun u => (1 : F) ⊗ₜ[K] i (basis (.inl u)))
        (fun v => (1 : F) ⊗ₜ[K] i (basis (.inr v)))
        (algebraMap S F ∘ MvPolynomial.X)).comap (tensorMarkedRead π F) := by
    change (QuotFunctor.toKernel L (ChartPoints.points K F L L'.h true ev)).val.restrictScalars F = _
    rw [he]
    simp only [hbasis]
    exact hker
  obtain ⟨χ, s, hs, j, hj, hcomp⟩ :=
    grassmannianSocleFamilyMap_graphClosure i hi hz π hπ I hcap basis L' ev hkernel
  let Chart (length : ℕ) :=
    FirstLayerChartWithGraphClosure K J m d length b a cap (Fintype.card B) (a*(b-a))
  have hchart : Chart n := by
    unfold Chart FirstLayerChartWithGraphClosure
    refine ⟨C, L', ev, ?_, hdim', ?_, ?_, hprime, hclosureDim, χ, s, hs, j, hj, _, ?_, ?_, hcomp⟩
    · rw [he]
      exact hcount
    · exact (congrArg (fun (z : {z : Cell L → F // Normal L n true (ops L z) (generators L z)}) =>
        ChartFirstLayerConditions (d := d) L E z.property (Fintype.card B)) he).mpr hfirst'
    · exact (congrArg (fun (z : {z : Cell L → F // Normal L n true (ops L z) (generators L z)}) =>
        FirstLayerOnClosure K J (d := d) L L'.h z.val z.property (Fintype.card B)) he).mpr hclosed'
    · exact grassmannianSocleFamilyMap_over i hi hz π hπ I hcap
    · exact grassmannianSocleFamilyMap_mono i hi hz π hπ I hcap
  exact (congrArg Chart hn).mp hchart

end HilbertQuarter.Mesh
