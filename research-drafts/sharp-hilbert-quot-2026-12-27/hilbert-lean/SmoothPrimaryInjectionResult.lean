import SmoothPrimaryInjection
import SmoothMovingRigidity

/-! # The checked injection in the intrinsic jet of the primary quotient -/
noncomputable section
open scoped Classical
namespace HilbertQuarter.SmoothJets

open PolyModule QuotFunctor ChartRing ChartPoints MatrixChart Jets Monomial Box
attribute [local instance] varType

variable {F R E₀ : Type} [Field F] [CommRing R] [Algebra F R] [Field E₀] [Algebra E₀ F]
  {m e v s : ℕ} {L : Frame m e} [Finite (Col L)] (hL : Valid L v)
  (a : Ring E₀ L v true →ₐ[E₀] F) (x : R →ₐ[F] F)
  (E : PolynomialJet F m v ≃ₐ[F] Jet x v) (hv : 0 < v)

theorem coordinatePrimaryJetEquiv_smul (hs : s ≤ v) (b : JetAlgebra F (Var m) s)
    (z : ChartJet L (record hL a).val s) :
    letI := chartJetModule L (record hL a).property s
    letI := primaryJetModule hL a x E hv hs
    coordinatePrimaryJetEquiv hL a x E hv (b • z) =
      depthCoordinates x E hv hs b • coordinatePrimaryJetEquiv hL a x E hv z := by
  let := chartJetModule L (record hL a).property s
  let := primaryJetModule hL a x E hv hs
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨u,rfl⟩ := (chartTail L (record hL a).val s).mkQ_surjective z
  change coordinatePrimaryJetEquiv hL a x E hv
    (chartJetAlgebraAction L (record hL a).property s (Ideal.Quotient.mk _ p)
      ((chartTail L (record hL a).val s).mkQ u)) =
    primaryJetAction hL a x E hv hs (depthCoordinates x E hv hs (Ideal.Quotient.mk _ p))
      (coordinatePrimaryJetEquiv hL a x E hv ((chartTail L (record hL a).val s).mkQ u))
  rw [chartJetAlgebraAction_quotient, coordinatePrimaryJetEquiv_mk, coordinatePrimaryJetEquiv_mk,
    depthCoordinates_mk, primaryJetAction_depthMap, coordinatePrimaryEquiv_action]
  rfl

/-- Transport the free chart jets to the actual quotient by the
intrinsic maximal-ideal power. The injection is linear over the
smaller smooth jet algebra itself. -/
theorem exists_primary_free_jet [NeZero v] (hs : s ≤ v) (J : Finset (Fin e))
    (h : Function.Injective (chartPositionJetAlgebraMap L (record hL a).property hL J hs)) :
    letI := primaryJetModule hL a x E hv hs
    ∃ f : (J → Jet x s) →ₗ[Jet x s] primaryJet hL a x E hv s, Function.Injective f := by
  let := chartJetModule L (record hL a).property s
  let := primaryJetModule hL a x E hv hs
  let T : JetAlgebra F (Var m) s ≃ₐ[F] Jet x s := depthCoordinates x E hv hs
  let u (v : J → Jet x s) (i : J) := T.symm (v i)
  let j := chartPositionJetAlgebraMap L (record hL a).property hL J hs
  let f := coordinatePrimaryJetEquiv hL a x E hv (s := s)
  refine ⟨{ toFun z := f (j (u z))
            map_add' z w := by
              change f (j (u (z+w))) = f (j (u z)) + f (j (u w))
              rw [show u (z+w) = u z + u w from funext (fun i => T.symm.map_add _ _),map_add,map_add]
            map_smul' b z := by
              change f (j (u (b • z))) = b • f (j (u z))
              rw [show u (b • z) = T.symm b • u z from funext (fun i => T.symm.map_mul _ _),
                map_smul,coordinatePrimaryJetEquiv_smul hL a x E hv hs]
              change T (T.symm b) • f (j (u z)) = b • f (j (u z))
              rw [T.apply_symm_apply] },?_⟩
  exact f.injective.comp (h.comp (fun _ _ he => funext fun i => T.symm.injective (congrFun he i)))

open AlgebraicGeometry FieldPointDimension AffineTest Mesh

/-- A near-leading geometric point of the actual smooth affine Quot
scheme has a dominant primary summand whose intrinsic jet contains
a free module of nearly full rank. -/
theorem smooth_affine_primary_rigidity {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H : ℕ, 0 < H ∧
      ∀ e n : ℕ, 0 < e → H*e ≤ n →
      ∀ (K S G : Type) [Field K] [CommRing S] [Algebra K S]
        [Field G] [IsAlgClosed G] [Algebra K G]
        [SmoothOfRelativeDimension (m+1) (Spec.algebraMap K S)]
        (Y : Scheme.{0}) (q : Y ⟶ affine K) (D : RepresentsAffineKernels (S := S) q e n)
        (P : AffinePresentation q) (j : P.I)
        (g : letI := P.chartAlgebra j; P.ring j →ₐ[K] G),
        (letI := P.chartAlgebra j
         (1-ζ)*rankDimension m e n ≤ ((Algebra.trdeg K g.range).toNat : ℝ)) →
        ∃ (B : AffineSupportRecords (m := m) (n := n) (P.realize j g)
              (D.point G (P.realize j g)).val) (i : Fin B.l),
          (1-ε)*(n:ℝ) < B.v i ∧
          letI := colType (B.L i) (B.valid i)
          let s := ⌊(1-ε)*baseRadius m ((n:ℝ)/e)⌋₊
          ∃ (hs : s ≤ B.v i) (J : Finset (Fin e)),
            (1-ε)*(e:ℝ) ≤ (J.card:ℝ) ∧
            let u := relativeAugmentation (B.x i)
            letI := primaryJetModule (B.valid i) (B.a i) u (B.coordinate i) (B.positive i) hs
            ∃ f : (J → Jet u s) →ₗ[Jet u s]
                primaryJet (B.valid i) (B.a i) u (B.coordinate i) (B.positive i) s,
              Function.Injective f := by
  obtain ⟨ζ,hζ,H,hH,hR⟩ := smooth_affine_point_rigidity hm hε hε'
  refine ⟨ζ,hζ,H,hH,?_⟩
  intro e n he hn K S G _ _ _ _ _ _ _ Y q D P j g hnear
  obtain ⟨B,i,hi,hs,J,hJ,hInj⟩ := hR e n he hn K S G Y q D P j g hnear
  let := colType (B.L i) (B.valid i)
  let : NeZero (B.v i) := ⟨(B.positive i).ne'⟩
  refine ⟨B,i,hi,hs,J,hJ,?_⟩
  exact exists_primary_free_jet (B.valid i) (B.a i) (relativeAugmentation (B.x i))
    (B.coordinate i) (B.positive i) hs J hInj

end HilbertQuarter.SmoothJets
