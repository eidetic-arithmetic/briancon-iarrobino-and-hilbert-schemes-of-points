import MeshFullJets
import PunctualJetCharts
import HilbertScheme

/-!
# Kernel containment and the ordinary fat point
-/
noncomputable section
open scoped Classical
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Monomial Jets PolyModule QuotFunctor
attribute [local instance] varType

variable {F : Type} [Field F] {m e n : ℕ} [NeZero n]
  (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
  (hL : Valid L n) (hx : Normal L n true (ops L x) (generators L x))

/-- If every position survives then the original polynomial-module kernel
has no terms below the chosen depth. -/
theorem kernel_le_power_of_full_jet {d : ℕ} (hd : d ≤ n)
    (hi : Function.Injective (chartPositionJetAlgebraMap L hx hL (Finset.univ : Finset (Fin e)) hd)) :
    PolyModule.kernel (ops L x) hx.1 (generators L x) ≤ power F m e d := by
  let W := (power F m e d).restrictScalars F
  let r := SmoothJets.reduceFreeLinear (A := F) (m := m) (e := e) (n := d)
  have hr : LinearMap.ker r = W := by
    ext f
    change f ∈ LinearMap.ker (SmoothJets.reduceFree (A := F) (m := m) (e := e) (n := d)) ↔ _
    rw [SmoothJets.ker_reduceFree]
    rfl
  let E₀ := LinearEquiv.funCongrLeft F (JetAlgebra F (Var m) d)
    (Equiv.subtypeUnivEquiv (fun j : Fin e => Finset.mem_univ j))
  let φ := (chartPositionJetMap L hx Finset.univ d).comp (positionJetAlgebraEquiv Finset.univ hd).toLinearMap
  have hφ : Function.Bijective φ :=
    ⟨hi, (chartPositionJetMap_univ_surjective L hL hx d).comp
      (positionJetAlgebraEquiv Finset.univ hd).surjective⟩
  let E : (Free F m e ⧸ W) ≃ₗ[F] ChartJet L x d := by
    rw [← hr]
    exact (r.quotKerEquivOfSurjective SmoothJets.reduceFree_surjective).trans
      (E₀.trans (LinearEquiv.ofBijective φ hφ))
  let f := (chartTail L x d).mkQ.comp (PolyModule.read (ops L x) hx.1 (generators L x))
  have hW : W ≤ LinearMap.ker f := by
    intro a ha
    rw [LinearMap.mem_ker]
    change (chartTail L x d).mkQ (PolyModule.read _ _ _ a) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [chartTail_eq_power L hx]; exact ⟨a,ha,rfl⟩)
  let g := W.liftQ f hW
  have hg_apply (a : Free F m e) : g (W.mkQ a) = f a :=
    LinearMap.congr_fun (W.liftQ_mkQ f hW) a
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨v,rfl⟩ := (chartTail L x d).mkQ_surjective a
    refine ⟨W.mkQ (QuotFunctor.sectionMap L F v),?_⟩
    rw [hg_apply]
    change (chartTail L x d).mkQ (PolyModule.read _ _ _ (QuotFunctor.sectionMap L F v)) = _
    rw [QuotFunctor.split L (ops L x) (generators L x) hx]
  have hgi : Function.Injective g := by
    have h : Function.Injective (g.comp E.symm.toLinearMap) :=
      LinearMap.injective_iff_surjective.mpr (hg.comp E.symm.surjective)
    intro u v he
    apply E.injective
    apply h
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using he
  intro a ha
  have hz : g (W.mkQ a) = 0 := by
    rw [hg_apply]
    change (chartTail L x d).mkQ (PolyModule.read _ _ _ a) = 0
    have hread : PolyModule.read (ops L x) hx.1 (generators L x) a = 0 := ha
    rw [hread,map_zero]
  exact (Submodule.Quotient.mk_eq_zero W).mp (hgi (hz.trans g.map_zero.symm))

/-- The rank-one ideal is contained in the maximal-ideal power, so the
ordinary fat point is a closed subscheme of the original punctual quotient. -/
theorem rank_one_ideal_le_power {L : Frame m 1} [Finite (Col L)] {z : Cell L → F}
    (hL : Valid L n) (hz : Normal L n true (ops L z) (generators L z))
    {d : ℕ} (hd : d ≤ n)
    (hi : Function.Injective (chartPositionJetAlgebraMap L hz hL (Finset.univ : Finset (Fin 1)) hd)) :
    HilbertScheme.ideals F m (PolyModule.kernel (ops L z) hz.1 (generators L z)) ≤ maximal F m ^ d := by
  rw [← HilbertScheme.power_eq]
  exact (HilbertScheme.ideals F m).monotone (kernel_le_power_of_full_jet L hL hz hd hi)

end HilbertQuarter.Box
