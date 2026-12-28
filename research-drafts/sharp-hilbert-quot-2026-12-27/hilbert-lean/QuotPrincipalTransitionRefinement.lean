import QuotPrincipalTransition
import QuotPrincipalKernelRefinement
import QuotSupportOpenRefinement

/-! # Compatibility of scheme transitions with principal refinement -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing MatrixChart Monomial Overlap PolyModule QuotPrincipal SmoothJets
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K : Type} [Field K] {m m' e n : ℕ}
    {J : Ideal (Pol K m)} {g g' : Pol K m} {I : Ideal (Pol K m')} {t t' : Pol K m'}

private abbrev Refines {m : ℕ} (J : Ideal (Pol K m)) (g h : Pol K m) :=
  PrimeSpectrum.basicOpen (Ideal.Quotient.mk J h) ≤ PrimeSpectrum.basicOpen (Ideal.Quotient.mk J g)

section Point

variable {A : Type} [CommRing A] [Algebra K A] (H : Refines J g g') (i : Index m e n)

private def refineSupportPoint (p : PrincipalSupportRing J g' i →ₐ[K] A) :
    PrincipalSupportRing J g i →ₐ[K] A :=
  let a := principalSupportPoints i J g' p
  awaySection (principalSupportDet i J g) a.val (principalSupportDet_refine J i H a.val a.property)

private theorem refineSupportPoint_underlying (p : PrincipalSupportRing J g' i →ₐ[K] A) :
    (principalSupportPoints i J g (refineSupportPoint H i p)).val =
      (principalSupportPoints i J g' p).val := by
  apply AlgHom.ext
  intro a
  let q := principalSupportPoints i J g' p
  exact awaySection_algebraMap (principalSupportDet i J g) q.val
    (principalSupportDet_refine J i H q.val q.property) a

private theorem refineSupportPoint_mem (p : PrincipalSupportRing J g' i →ₐ[K] A)
    (w : Fin e → LocalizedTest J g A) :
    QuotPrincipal.vectors (principalTestRefine J H) w ∈ (principalSupportKernels i J g' p).val ↔
      w ∈ (principalSupportKernels i J g (refineSupportPoint H i p)).val := by
  let a := principalSupportPoints i J g' p
  let b := principalSupportPoints i J g (refineSupportPoint H i p)
  have hba : b.val = a.val := refineSupportPoint_underlying H i p
  change QuotPrincipal.vectors (principalTestRefine J H) w ∈ supportedKernel i J g' a.val a.property ↔
    w ∈ supportedKernel i J g b.val b.property
  have hb : b = ⟨a.val, principalSupportDet_refine J i H a.val a.property⟩ := Subtype.ext hba
  rw [hb]
  exact supportedKernel_refine_mem J i H a.val a.property w

private theorem refineSupportPoint_realize (p : PrincipalSupportRing J g' i →ₐ[K] A) :
    principalSupportRealize J g' i p ≫ (presentedConditions J).cutScheme.homOfLE
        (principalSupportOpen_mono (e := e) (n := n) J H) =
      principalSupportRealize J g i (refineSupportPoint H i p) := by
  rw [← cancel_mono (principalSupportOpen (e := e) (n := n) J g).ι, Category.assoc,
    Scheme.homOfLE_ι, principalSupportRealize_ι, principalSupportRealize_ι,
    refineSupportPoint_underlying]

end Point

variable (HJ : Refines J g g') (HI : Refines I t t')
    (F : PrincipalAmbient J g ≃ₐ[K] PrincipalAmbient I t)
    (F' : PrincipalAmbient J g' ≃ₐ[K] PrincipalAmbient I t')
    (G : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t))ˣ)
    (G' : (Matrix (Fin e) (Fin e) (PrincipalAmbient I t'))ˣ)

theorem principalAmbientTransition_refine {A : Type} [CommRing A] [Algebra K A]
    (H : ∀ x : PrincipalAmbient J g, principalAmbientRefine I HI (F x) =
      F' (principalAmbientRefine J HJ x)) (x : LocalizedTest J g A) :
    principalTestRefine I HI (principalAmbientTransition F x) =
      principalAmbientTransition F' (principalTestRefine J HJ x) := by
  obtain ⟨w, rfl⟩ := (principalAmbientTensor J g).surjective x
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp [principalAmbientTransition, H]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem principalFrameTransition_refine {A : Type} [CommRing A] [Algebra K A] :
    Units.map (principalTestRefine (A := A) I HI).toRingHom.mapMatrix.toMonoidHom
      (principalFrameTransition G) = principalFrameTransition (mapFrame (principalAmbientRefine I HI) G) := by
  apply Units.ext
  ext i j
  change principalTestRefine I HI (principalAmbientTensor I t ((1 : A) ⊗ₜ[K] G.val i j)) =
    principalAmbientTensor I t' ((1 : A) ⊗ₜ[K] principalAmbientRefine I HI (G.val i j))
  exact principalTestRefine_tmul I HI 1 (G.val i j)

private theorem refine_transition_kernel {A : Type} [CommRing A] [Algebra K A]
    (hF : ∀ x : LocalizedTest J g A, principalTestRefine I HI (principalAmbientTransition F x) =
      principalAmbientTransition F' (principalTestRefine J HJ x))
    (hG : Units.map (principalTestRefine (A := A) I HI).toRingHom.mapMatrix.toMonoidHom
      (principalFrameTransition G) = principalFrameTransition G')
    (i : Index m e n) (j : Index m' e n) (p : PrincipalTransitionSource i j F' G' A) :
    (principalSupportKernels j I t (refineSupportPoint HI j (principalTransitionPoints i j F' G' p).val)).val =
      principalTransitionKernel F G (principalSupportKernels i J g (refineSupportPoint HJ i p.val)).val := by
  let q := (principalTransitionPoints i j F' G' p).val
  let v := markedTransitionVector (principalAmbientTransition (A := A) F) (principalFrameTransition G)
  let v' := markedTransitionVector (principalAmbientTransition (A := A) F') (principalFrameTransition G')
  let W := (principalSupportKernels i J g (refineSupportPoint HJ i p.val)).val
  let W' := (principalSupportKernels i J g' p.val).val
  have mem_v (w : Fin e → LocalizedTest J g A) :
      v w ∈ principalTransitionKernel F G W ↔ w ∈ W := by
    change v w ∈ W.map v.toLinearMap ↔ w ∈ W
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  have mem_v' (w : Fin e → LocalizedTest J g' A) :
      v' w ∈ principalTransitionKernel F' G' W' ↔ w ∈ W' := by
    change v' w ∈ W'.map v'.toLinearMap ↔ w ∈ W'
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  ext a
  obtain ⟨w, rfl⟩ := v.surjective a
  have hvec : QuotPrincipal.vectors (principalTestRefine I HI) (v w) =
      v' (QuotPrincipal.vectors (principalTestRefine J HJ) w) :=
    markedTransitionVector_natural _ _ _ _ (principalTestRefine J HJ).toRingHom
      (principalTestRefine I HI).toRingHom hF hG w
  calc
    v w ∈ (principalSupportKernels j I t (refineSupportPoint HI j q)).val ↔
        QuotPrincipal.vectors (principalTestRefine I HI) (v w) ∈ (principalSupportKernels j I t' q).val :=
      (refineSupportPoint_mem HI j q _).symm
    _ ↔ QuotPrincipal.vectors (principalTestRefine J HJ) w ∈ W' := by
      rw [hvec, show (principalSupportKernels j I t' q).val = principalTransitionKernel F' G' W' from
        principalTransitionPoints_kernel i j F' G' p]
      exact mem_v' _
    _ ↔ w ∈ W := refineSupportPoint_mem HJ i p.val w
    _ ↔ v w ∈ principalTransitionKernel F G W := (mem_v w).symm

private theorem refine_transition_on_point {A : Type} [CommRing A] [Algebra K A]
    (hF : ∀ x : LocalizedTest J g A, principalTestRefine I HI (principalAmbientTransition F x) =
      principalAmbientTransition F' (principalTestRefine J HJ x))
    (hG : Units.map (principalTestRefine (A := A) I HI).toRingHom.mapMatrix.toMonoidHom
      (principalFrameTransition G) = principalFrameTransition G')
    (i : Index m e n) (j : Index m' e n) (p : PrincipalTransitionSource i j F' G' A) :
    (principalSupportRealize J g' i p.val ≫ (presentedConditions J).cutScheme.homOfLE
        (principalSupportOpen_mono (e := e) (n := n) J HJ)) ≫ principalSupportTransition F G =
      (principalSupportRealize J g' i p.val ≫ principalSupportTransition F' G') ≫
        (presentedConditions I).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) I HI) := by
  let q := refineSupportPoint HI j (principalTransitionPoints i j F' G' p).val
  have hq := refine_transition_kernel HJ HI F F' G G' hF hG i j p
  let p₀ : PrincipalTransitionSource i j F G A :=
    ⟨refineSupportPoint HJ i p.val, hq ▸ (principalSupportKernels j I t q).property⟩
  have htar := principalTransitionPoints_kernel i j F G p₀
  have he := (principalSupportRealize_eq_iff_kernel I t
    (principalTransitionPoints i j F G p₀).val q).mpr (htar.trans hq.symm)
  rw [refineSupportPoint_realize HJ i p.val, principalSupportTransition_realize F' G' i j p,
    refineSupportPoint_realize HI j (principalTransitionPoints i j F' G' p).val]
  exact (principalSupportTransition_realize F G i j p₀).trans he

/-- The scheme maps commute with principal restriction when the
coordinate and frame transitions restrict compatibly. The test rings
in the proof are the actual universal rings of the basis cuts. -/
theorem principalSupportTransition_refine
    (hF : ∀ (A : Type) [CommRing A] [Algebra K A] (x : LocalizedTest J g A),
      principalTestRefine I HI (principalAmbientTransition F x) =
        principalAmbientTransition F' (principalTestRefine J HJ x))
    (hG : ∀ (A : Type) [CommRing A] [Algebra K A],
      Units.map (principalTestRefine (A := A) I HI).toRingHom.mapMatrix.toMonoidHom
        (principalFrameTransition G) = principalFrameTransition G') :
    (presentedConditions J).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) J HJ) ≫
        principalSupportTransition F G =
      principalSupportTransition F' G' ≫
        (presentedConditions I).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) I HI) := by
  apply (principalTransitionCover F' G').hom_ext
  rintro ⟨i, j⟩
  change Index m e n at i
  change Index m' e n at j
  rw [← Category.assoc, ← Category.assoc]
  exact refine_transition_on_point HJ HI F F' G G' (hF _) (hG _) i j
    (principalTransitionUniversalPoint i j F' G')

/-- It suffices to check the restriction of coordinates and frames over
the original field. The compatibility then holds over every test ring. -/
theorem principalSupportTransition_refine_of_ambient
    (hF : ∀ x : PrincipalAmbient J g, principalAmbientRefine I HI (F x) =
      F' (principalAmbientRefine J HJ x))
    (hG : mapFrame (principalAmbientRefine I HI) G = G') :
    (presentedConditions J).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) J HJ) ≫
        principalSupportTransition F G =
      principalSupportTransition F' G' ≫
        (presentedConditions I).cutScheme.homOfLE (principalSupportOpen_mono (e := e) (n := n) I HI) := by
  apply principalSupportTransition_refine HJ HI F F' G G'
  · intro A _ _ x
    exact principalAmbientTransition_refine HJ HI F F' hF x
  · intro A _ _
    rw [principalFrameTransition_refine, hG]

end HilbertQuarter.QuotScheme
