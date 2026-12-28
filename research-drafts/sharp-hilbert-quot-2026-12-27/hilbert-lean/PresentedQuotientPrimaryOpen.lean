import PresentedQuotientPrimaryChart
import PrimaryJetSupportProduct
import PrimaryJetQuotientTransport
import PrimaryJetSplitEncoding
import SmoothPrimaryJetOpen

/-! # Dense-open transport on an actual integral presented Quot chart -/

noncomputable section
open AlgebraicGeometry Matrix MvPolynomial
open scoped Classical TensorProduct

namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule SmoothJets
open PrimaryCertificate BasicOpenColumns AlgebraicSpread

attribute [local instance] varType

private theorem evaluate_zero_vectors {R F U E V : Type} [CommRing R] [CommRing F]
    (f : R →+* F) (x : U → F) :
    evalFamily f x (fun _ : E => (0 : V → MvPolynomial U R)) = (fun _ : E => (0 : V → F)) := by
  funext e j
  exact map_zero (eval₂Hom f x)

/-- A dense chart open with fixed free rank, primary length, and jet
depth, measured in the actual normalized field-valued quotients. -/
def GeometricPresentedPrimaryOpen {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {m e n : ℕ} (i : Index m e n) (J : Ideal (Pol K m)) (z : PresentedChart i J →ₐ[K] R)
    (v d : ℕ) (A : Type) : Prop :=
  let S := Pol K m ⧸ J
  ∃ b : R, b ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)) ∧
    ∀ (F : Type) [Field F] [Algebra K F] (ψ : R →ₐ[K] F), ψ b ≠ 0 →
      let F' := AlgebraicClosure F
      let p' := ((IsScalarTower.toAlgHom K F F').comp ψ).comp z
      ∃ (D : Split (Var m) (Col i.L) (Fin v) F') (p : S →ₐ[K] F')
        (M : Module (F' ⊗[K] S) (Fin v → F')),
        letI := M
        ∃ tower : IsScalarTower F' (F' ⊗[K] S) (Fin v → F'),
        letI := tower
        IsPrimary (presentedCoordinateMatrix i J p') (fun _ : Unit => 0) (fun _ : Unit => 0) D ∧
        (∀ j, relativeAugmentation p (polynomialToTensor (F := F') J (X j)) = D.atPoint j) ∧
        (∀ j u, (D.centered j + D.atPoint j • 1) *ᵥ u =
          polynomialToTensor (F := F') J (X j) • u) ∧
        letI := depthQuotientModule (M := Fin v → F') (relativeAugmentation p) d
        ∃ f' : (A → Jet (relativeAugmentation p) d) →ₗ[Jet (relativeAugmentation p) d]
            depthQuotient (M := Fin v → F') (relativeAugmentation p) d,
          Function.Injective f'

variable {K R Q G P A : Type}
    [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [qField : Field Q] [rqAlg : Algebra R Q] [rqFrac : IsFractionRing R Q]
    [Field G] [Algebra K G] [qgAlg : Algebra Q G] [Algebra R G] [IsScalarTower K R G]
    [rqg : IsScalarTower R Q G] [qg : Algebra.IsAlgebraic Q G]
    [Fintype A] [Nonempty A]
    {m e n : ℕ} (i : Index m e n) (J : Ideal (Pol K m))
    (z : PresentedChart i J →ₐ[K] R)

local notation "S" => Pol K m ⧸ J
local notation "g" => AlgHom.comp (IsScalarTower.toAlgHom K R G) z

include qField rqAlg rqFrac qgAlg rqg qg in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A free intrinsic jet in a chosen factor of the actual geometric
generic quotient survives, with the same support length and free rank,
on a dense open of the integral normalized Quot chart family. -/
theorem presented_primary_family_of_generic_certificate {r : ℕ}
    [SmoothOfRelativeDimension r (Spec.algebraMap K S)]
    (x : P → S →ₐ[K] G) (len : P → ℕ)
    (N : ∀ t, Submodule (Jet (relativeAugmentation (x t)) (len t))
      (Fin e → Jet (relativeAugmentation (x t)) (len t)))
    (t : P) (ht₀ : 0 < len t)
    (D : Split (Var m) (Col i.L) (Fin (len t)) G)
    (B : (Fin (len t) → G) ≃ₗ[G] ((Fin e → Jet (relativeAugmentation (x t)) (len t)) ⧸ N t))
    (v : Fin e → Fin (len t) → G)
    (hD : IsPrimary (presentedCoordinateMatrix i J g) (presentedGenerators i J g) v D)
    (hC : ∀ (j : Var m) (u : Fin (len t) → G), B (D.centered j *ᵥ u) =
      (Ideal.Quotient.mk (RingHom.ker (relativeAugmentation (x t)).toRingHom ^ len t)
        (presentedCoordinateShift J (relativeAugmentation (x t)) j) :
          Jet (relativeAugmentation (x t)) (len t)) • B u)
    {d : ℕ} (hd : 0 < d) [FiniteDimensional G (Jet (relativeAugmentation (x t)) d)]
    (f :
      let M₀ := (Fin e → Jet (relativeAugmentation (x t)) (len t)) ⧸ N t
      letI := restrictJetModule (v := len t) (relativeAugmentation (x t)) M₀
      letI := restrictJetModule_baseTower (v := len t) (relativeAugmentation (x t)) M₀
      letI := depthQuotientModule (M := M₀) (relativeAugmentation (x t)) d
      (A → Jet (relativeAugmentation (x t)) d) →ₗ[Jet (relativeAugmentation (x t)) d]
        depthQuotient (M := M₀) (relativeAugmentation (x t)) d)
    (hf : Function.Injective f) :
    GeometricPresentedPrimaryOpen i J z (len t) d A := by
  let V := Fin (len t)
  let _ : Nonempty V := ⟨⟨0,ht₀⟩⟩
  let C := Col i.L
  let I := Var m
  let U := SplitVariable I C V
  let T (j : I) : Matrix C C (MvPolynomial U R) :=
    (presentedCoordinateMatrix i J z j).map MvPolynomial.C
  have hT {F' : Type} [Field F'] [Algebra K F'] (ψ : R →ₐ[K] F') (w : U → F') :
      (fun j => (T j).map (eval₂Hom ψ.toRingHom w)) =
        presentedCoordinateMatrix i J (ψ.comp z) := by
    funext j
    rw [← presentedCoordinateMatrix_natural i J z ψ]
    ext a b
    simp only [T,Matrix.map_apply,MvPolynomial.eval₂Hom_C]
    rfl
  let M₀ := (Fin e → Jet (relativeAugmentation (x t)) (len t)) ⧸ N t
  let _ := restrictJetModule (v := len t) (relativeAugmentation (x t)) M₀
  let _ := restrictJetModule_baseTower (v := len t) (relativeAugmentation (x t)) M₀
  let _ := B.toAddEquiv.module (G ⊗[K] S)
  let _ := B.isScalarTower (G ⊗[K] S)
  let B' := B.toAddEquiv.linearEquiv (G ⊗[K] S)
  let _ := depthQuotientModule (M := V → G) (relativeAugmentation (x t)) d
  let _ := depthQuotientModule (M := LocalPiece (relativeAugmentation ∘ x) len N t)
    (relativeAugmentation (x t)) d
  let E := depthQuotientEquiv (relativeAugmentation (x t)) d B'
  let f' := E.symm.toLinearMap.comp f
  have hf' : Function.Injective f' := E.symm.injective.comp hf
  let D' : Split I C V (MvPolynomial U R) := polynomialSplit R
  let w : U → G := D.entries
  let φ := IsScalarTower.toAlgHom K R G
  have hD' : D'.map (eval₂Hom (algebraMap R G) w) = D :=
    polynomialSplit_eval _ D
  have hs : IsPrimary (fun j => (T j).map (eval₂Hom (algebraMap R G) w))
      (evalFamily (algebraMap R G) w (fun _ : Unit => 0))
      (evalFamily (algebraMap R G) w (fun _ : Unit => 0)) (D'.map (eval₂Hom (algebraMap R G) w)) := by
    rw [hD',show (fun j => (T j).map (eval₂Hom (algebraMap R G) w)) = _ from hT φ w,
      evaluate_zero_vectors,evaluate_zero_vectors]
    exact ⟨hD.retraction,hD.embed_action,hD.retract_action,fun _ => Matrix.mulVec_zero _,
      hD.nilpotent,hD.complement⟩
  have ha (j : I) (u : V → G) : (D'.map (eval₂Hom (algebraMap R G) w)).centered j *ᵥ u =
      presentedCoordinateShift J (relativeAugmentation (x t)) j • u := by
    rw [hD']
    apply B'.injective
    rw [B'.map_smul]
    change B (D.centered j *ᵥ u) = _ • B u
    exact hC j u
  obtain ⟨b,hb,hopen,H⟩ := smooth_primary_free_on_basicOpen (Q := Q) (r := r)
    w T (fun _ : Unit => 0) (fun _ : Unit => 0) D' hd hs
    (polynomialToTensor (F := G) J) (polynomialToTensor_surjective (F := G) J) (x t) ha f' hf'
  refine ⟨b,hb,hopen,fun F _ _ ψ hψ => ?_⟩
  obtain ⟨y,_,hP,hFree⟩ := H F ψ.toRingHom hψ
  let F' := AlgebraicClosure F
  let ψ' := (IsScalarTower.toAlgHom K F F').comp ψ
  let p' := ψ'.comp z
  let action := presentedTensorAction i J p'
  let _ := Module.compHom (Space i.L F') action.toRingHom
  let _ : IsScalarTower F' (F' ⊗[K] S) (Space i.L F') := ⟨fun c a u => by
    change action (c • a) u = c • action a u
    rw [map_smul]
    rfl⟩
  have hA (j : I) (u : Space i.L F') :
      (T j).map (eval₂Hom ψ'.toRingHom y) *ᵥ u = polynomialToTensor (F := F') J (X j) • u := by
    rw [congrFun (hT ψ' y) j,presentedCoordinateMatrix_mulVec]
    exact (LinearMap.congr_fun (presentedTensorAction_polynomial i J p' (X j)) u).symm
  obtain ⟨p,M,hTower,hp,hAct,hF⟩ := hFree (polynomialToTensor (F := F') J)
    (polynomialToTensor_surjective (F := F') J) hA
  have he := hT ψ' y
  change IsPrimary (fun j => (T j).map (eval₂Hom ψ'.toRingHom y)) _ _
      (D'.map (eval₂Hom ψ'.toRingHom y)) at hP
  rw [he] at hP
  refine ⟨D'.map (eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp ψ.toRingHom) y),
    p,M,hTower,?_,hp,?_,hF⟩
  · have hψMap : ψ'.toRingHom = (algebraMap F F').comp ψ.toRingHom := by
      ext a
      rfl
    rw [hψMap] at hP
    simpa only [evaluate_zero_vectors] using hP
  · intro j u
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hAct,sub_smul,algebraMap_smul,
      hp,sub_add_cancel]

end HilbertQuarter.QuotScheme
