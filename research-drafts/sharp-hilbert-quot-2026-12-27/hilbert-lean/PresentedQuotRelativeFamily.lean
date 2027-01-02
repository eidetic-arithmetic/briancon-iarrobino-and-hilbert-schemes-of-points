import PresentedQuotAffineSheaf
import RelativeQuotAffineFamilyConstruction
import Mathlib.RingTheory.FiniteStability

/-! # The relative family of an affine test of the presented Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 350000

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient PolyModule RelativeQuotRestriction

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (J : Ideal (Pol K m))

local notation "S" => A ⊗[K] (Pol K m ⧸ J)
local notation "R" => CommRingCat.of S
local notation "P" => ModuleCat.of R (Fin e → S)

/-- The marked quotient on the affine ambient represented by an affine
test of the presented Quot scheme. -/
def presentedAffineMarkedFamily (u : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    Presentation P :=
  ofKernel (kernelEquiv P (presentedAffineSheafPoints J u).val)

/-- An affine test point of a presented chart gives an actual marked
relative family in a separated ambient scheme with the stated affine frame.
Restriction recovers the represented marked quotient. The target is the
pushforward from its original affine annihilator support. -/
theorem presentedAffineMarkedFamily_extends_on_annihilator
    (u : AffinePresentedPoints (A := A) (e := e) (n := n) J)
    {X : Scheme} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A)) [IsSeparated f]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A S)))
    {E : X.Modules} [E.IsQuasicoherent]
    (hE : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(E, W))
    (b : E.restrict j ≅ tilde P) :
    let V := ModuleCat.of R ((Fin e → S) ⧸ kernelEquiv P (presentedAffineSheafPoints J u).val)
    let k := annihilatorSupportι V ≫ j
    let Q := (Scheme.Modules.pushforward k).obj (tilde (annihilatorSupportModule V))
    IsClosedImmersion k ∧
      ∃ p : E ⟶ Q, Epi p ∧ IsRelativeQuotFamily f Q n ∧
        ∃ a : Q.restrict j ≅ (presentedAffineMarkedFamily J u).target,
          (Scheme.Modules.restrictFunctor j).map p ≫ a.hom =
            b.hom ≫ (presentedAffineMarkedFamily J u).hom := by
  let _ := ChartRing.varType m
  let _ : Algebra.FiniteType K (Pol K m ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective
  let W := kernelEquiv P (presentedAffineSheafPoints J u).val
  let V := ModuleCat.of R ((Fin e → S) ⧸ W)
  have h := (presentedAffineSheafPoints J u).property
  let _ : Module.Finite A V := h.1
  let _ : Module.Projective A V := h.2.1
  let _ : Epi (presentedAffineMarkedFamily J u).hom := (presentedAffineMarkedFamily J u).epi
  let p := b.hom ≫ (presentedAffineMarkedFamily J u).hom
  let _ : Epi p := inferInstanceAs (Epi (b.hom ≫ (presentedAffineMarkedFamily J u).hom))
  exact exists_marked_relativeQuotFamily_on_affine_annihilator V n h.2.2 j f hj hE p

/-- An affine test point extends to the separated ambient scheme and
restriction recovers its marked quotient. -/
theorem presentedAffineMarkedFamily_extends
    (u : AffinePresentedPoints (A := A) (e := e) (n := n) J)
    {X : Scheme} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A)) [IsSeparated f]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A S)))
    {E : X.Modules} [E.IsQuasicoherent]
    (hE : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(E, W))
    (b : E.restrict j ≅ tilde P) :
    ∃ (Q : X.Modules) (p : E ⟶ Q), Epi p ∧ IsRelativeQuotFamily f Q n ∧
      ∃ a : Q.restrict j ≅ (presentedAffineMarkedFamily J u).target,
        (Scheme.Modules.restrictFunctor j).map p ≫ a.hom =
          b.hom ≫ (presentedAffineMarkedFamily J u).hom := by
  obtain ⟨_, p, hp, hQ, a, ha⟩ :=
    presentedAffineMarkedFamily_extends_on_annihilator J u j f hj hE b
  exact ⟨_, p, hp, hQ, a, ha⟩

/-- Restrict a supported relative quotient to the affine framed open and
recover its affine test point, together with the marked comparison. -/
theorem presentedAffineMarkedFamily_of_supportedEpimorphism
    {X : Scheme} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (CommRingCat.of A))
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A S)))
    {E Q : X.Modules} (p : E ⟶ Q) [Epi p] (hQ : IsRelativeQuotFamily f Q n)
    (C : Set X) (hC : IsClosed C) (hinside : C ⊆ j.opensRange)
    (hzero : VanishesOn Q ⟨Cᶜ, hC.isOpen_compl⟩) (b : E.restrict j ≅ tilde P) :
    ∃ u : AffinePresentedPoints (A := A) (e := e) (n := n) J,
      ∃ a : Q.restrict j ≅ (presentedAffineMarkedFamily J u).target,
        (Scheme.Modules.restrictFunctor j).map p ≫ a.hom = b.hom ≫ (presentedAffineMarkedFamily J u).hom := by
  let _ : Q.IsQuasicoherent := hQ.quasiCoherent
  let F := Scheme.Modules.restrictFunctor j
  let _ : Epi (F.map p) :=
    (Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.restrictAdjunction j)).preserves p
  let L : Presentation P := ⟨Q.restrict j, inferInstance, b.inv ≫ F.map p, inferInstance⟩
  let W := sectionKernel L
  let V := ModuleCat.of R ((Fin e → S) ⧸ W)
  have hW : sectionKernel L = sectionKernel (ofKernel W) := (sectionKernel_ofKernel W).symm
  obtain ⟨a, ha⟩ := (same_iff_kernel_eq _ _).mpr hW
  have hV := finite_projective_rank_of_supportedAffine_pushforward V j f hj Q C hC hinside hzero a n
    hQ.locallyFreeRank
  let y : {P₁ : Quotients P // affineSheafFamily (n := n) J P₁} := ⟨classOf L, hV⟩
  let u := (presentedAffineSheafPoints J).symm y
  have hu : (presentedAffineSheafPoints J u).val = classOf L :=
    congrArg Subtype.val ((presentedAffineSheafPoints J).apply_symm_apply y)
  have he : presentedAffineMarkedFamily J u = ofKernel W := by
    unfold presentedAffineMarkedFamily
    rw [hu, kernelEquiv_classOf]
  refine ⟨u, ?_⟩
  rw [he]
  refine ⟨a, ?_⟩
  change F.map p ≫ a.hom = b.hom ≫ (ofKernel W).hom
  have hm : (b.inv ≫ F.map p) ≫ a.hom = (ofKernel W).hom := ha
  rw [← hm, Category.assoc, Iso.hom_inv_id_assoc]

/-- The restricted marking determines the affine test point. -/
theorem presentedAffineMarkedFamily_unique {X : Scheme} (j : Spec R ⟶ X) [IsOpenImmersion j]
    {E Q : X.Modules} (p : E ⟶ Q) (b : E.restrict j ≅ tilde P)
    {u v : AffinePresentedPoints (A := A) (e := e) (n := n) J}
    (a : Q.restrict j ≅ (presentedAffineMarkedFamily J u).target)
    (c : Q.restrict j ≅ (presentedAffineMarkedFamily J v).target)
    (ha : (Scheme.Modules.restrictFunctor j).map p ≫ a.hom = b.hom ≫ (presentedAffineMarkedFamily J u).hom)
    (hc : (Scheme.Modules.restrictFunctor j).map p ≫ c.hom = b.hom ≫ (presentedAffineMarkedFamily J v).hom) :
    u = v := by
  let U := presentedAffineMarkedFamily J u
  let V := presentedAffineMarkedFamily J v
  have eq : U.hom ≫ (a.symm ≪≫ c).hom = V.hom := by
    apply (cancel_epi b.hom).mp
    change b.hom ≫ U.hom ≫ a.inv ≫ c.hom = _
    rw [← Category.assoc b.hom, ← ha, Category.assoc, Iso.hom_inv_id_assoc, hc]
  have h := (same_iff_kernel_eq U V).mp ⟨a.symm ≪≫ c, eq⟩
  apply (presentedAffineSheafPoints J).injective
  apply Subtype.ext
  apply (kernelEquiv P).injective
  exact (sectionKernel_ofKernel _).symm.trans (h.trans (sectionKernel_ofKernel _))

end HilbertQuarter.QuotScheme
