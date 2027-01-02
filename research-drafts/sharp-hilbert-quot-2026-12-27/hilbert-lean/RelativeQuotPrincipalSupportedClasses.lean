import RelativeQuotFramedPointFamily
import RelativeQuotPrincipalAmbientComparison
import QuotSupportKernelCompare

/-! # Ambient families of affine tests of principal support opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineSheafQuotient AffineTest Overlap PolyModule RelativeQuotRestriction SmoothJets

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048
set_option maxHeartbeats 650000

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {X : Scheme.{0}} {q : X ⟶ affine K} {r e n : ℕ} {N : X.Modules}
    (U : FramedModel (q := q) N r e)

local notation "Y" => pullback (Spec.algebraMap K B) q
local notation "E" => Functor.obj (Scheme.Modules.pullback (pullback.snd (Spec.algebraMap K B) q)) N
local notation "π" => pullback.fst (Spec.algebraMap K B) q
local notation "R" => CommRingCat.of (B ⊗[K] (Pol K U.a ⧸ U.J))
local notation "P" => ModuleCat.of R (Fin e → R)

/-- An affine test of a principal support open has a marked ambient
extension whose canonical annihilator support is inside the base change
of the corresponding ambient principal open. -/
theorem exists_principal_supported_chartMark [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W))
    (g : Pol K U.a) (u : AffinePresentedPoints (A := B) (e := e) (n := n) U.J)
    (hu : ∃ v : affine B ⟶ (principalSupportOpen (e := e) (n := n) U.J g : Scheme),
      v ≫ (principalSupportOpen U.J g).ι = u.val) :
    ∃ Q : MarkedRelativeQuotPresentation π E n,
      (Q.supportIdeal.support : Set ↥(Y : Scheme.{0})) ⊆ (U.baseChangePrincipalMap (A := B) g).opensRange ∧
        HasPresentedChartMark U.J (U.baseChangeAmbientMap B) π (U.baseChangeAmbientTildeFrame B) u Q := by
  obtain ⟨hk, p, hp, hQ, a, ha⟩ := U.affinePoint_hasRelativeFamily_on_annihilator B hE u
  let V := ModuleCat.of R ((Fin e → R) ⧸ AffineSheafQuotient.kernelEquiv P (presentedAffineSheafPoints U.J u).val)
  let k := annihilatorSupportι V ≫ U.baseChangeAmbientMap B
  let M := (Scheme.Modules.pushforward k).obj (tilde (annihilatorSupportModule V))
  let Q : MarkedRelativeQuotPresentation π E n := ⟨M, p, hp, hQ⟩
  let _ : IsClosedImmersion k := hk
  let _ : M.IsQuasicoherent := hQ.quasiCoherent
  have hC : IsClosed (Set.range k) := k.isClosedEmbedding.isClosed_range
  let W : Scheme.Opens Y := ⟨(Set.range k)ᶜ, hC.isOpen_compl⟩
  have hz : VanishesOn M W :=
    pushforward_vanishesOn_compl_of_range_subset k (tilde (annihilatorSupportModule V))
      (Set.range k) hC le_rfl
  have hd : Disjoint (Q.supportIdeal.support : Set ↥(Y : Scheme.{0})) (W : Set ↥(Y : Scheme.{0})) :=
    annihilatorSupport_disjoint_of_vanishes M hQ.finiteSections W fun S => hz S
  refine ⟨Q, ?_, a, ha⟩
  have hR : Set.range k ⊆ (U.baseChangePrincipalMap (A := B) g).opensRange :=
    affineSheafFamilySupport_comp_subset_localization U.J g u hu (U.baseChangeAmbientMap B)
  intro x hx
  apply hR
  by_contra hx'
  exact Set.disjoint_left.mp hd hx hx'

/-- A normalized point with unit support determinant has an ambient
marked extension supported on the specified principal ambient open. -/
theorem exists_principal_supported_normalizedMark [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W))
    (g : Pol K U.a) (i : Index U.a e n) (u : PresentedChart i U.J →ₐ[K] B)
    (hu : IsUnit (u (principalSupportDet i U.J g))) :
    ∃ Q : MarkedRelativeQuotPresentation π E n,
      (Q.supportIdeal.support : Set ↥(Y : Scheme.{0})) ⊆ (U.baseChangePrincipalMap (A := B) g).opensRange ∧
        HasPresentedChartMark U.J (U.baseChangeAmbientMap B) π (U.baseChangeAmbientTildeFrame B)
          (affinePresentedChartPoint i U.J u) Q := by
  let p := (principalSupportPoints (A := B) i U.J g).symm ⟨u, hu⟩
  have hp : (principalSupportPoints i U.J g p).val = u :=
    congrArg Subtype.val ((principalSupportPoints i U.J g).apply_symm_apply ⟨u, hu⟩)
  refine U.exists_principal_supported_chartMark hE g (affinePresentedChartPoint i U.J u)
    ⟨principalSupportRealize U.J g i p, ?_⟩
  change principalSupportRealize U.J g i p ≫ (principalSupportOpen U.J g).ι =
    presentedRealize U.J i u
  rw [principalSupportRealize_ι, hp]

end HilbertQuarter.QuotScheme.FramedModel
