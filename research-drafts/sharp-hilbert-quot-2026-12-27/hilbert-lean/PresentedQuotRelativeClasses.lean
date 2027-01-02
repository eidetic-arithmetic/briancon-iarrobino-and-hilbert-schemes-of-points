import PresentedQuotRelativeFamily
import RelativeQuotMarkedClasses
import RelativeQuotFramedAffineBaseChange

/-! # A framed affine test classifies the supported marked relative families -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient PolyModule RelativeQuotRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
  (J : Ideal (Pol K m))

local notation "S" => A ⊗[K] (Pol K m ⧸ J)
local notation "R" => CommRingCat.of (A ⊗[K] (Pol K m ⧸ J))
local notation "P" => ModuleCat.of (CommRingCat.of (A ⊗[K] (Pol K m ⧸ J)))
  (Fin e → (A ⊗[K] (Pol K m ⧸ J)))
local notation "Points" => AffinePresentedPoints (A := A) (e := e) (n := n) J

variable {X : Scheme.{0}} (j : Spec (CommRingCat.of (A ⊗[K] (Pol K m ⧸ J))) ⟶ X) [IsOpenImmersion j]
  (f : X ⟶ Spec (CommRingCat.of A))
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[K] (Pol K m ⧸ J)))))
  {E : X.Modules}
  (b : E.restrict j ≅ tilde (ModuleCat.of (CommRingCat.of (A ⊗[K] (Pol K m ⧸ J)))
    (Fin e → (A ⊗[K] (Pol K m ⧸ J)))))

/-- Being classified by an affine point means that the marked map agrees
with the marked map from that point in the given frame. -/
def HasPresentedChartMark (frame : E.restrict j ≅ tilde P)
    (u : Points) (Q : MarkedRelativeQuotPresentation f E n) : Prop :=
  ∃ a : Q.target.restrict j ≅ (presentedAffineMarkedFamily (A := A) (e := e) (n := n) J u).target,
    (Scheme.Modules.restrictFunctor j).map Q.hom ≫ a.hom =
      frame.hom ≫ (presentedAffineMarkedFamily (A := A) (e := e) (n := n) J u).hom

include b

include hj in
private theorem exists_supported_presentation [IsSeparated f] [E.IsQuasicoherent]
    (_hE : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(E, W)) (u : Points) :
    ∃ Q : MarkedRelativeQuotPresentation f E n,
      (Q.supportIdeal.support : Set X) ⊆ j.opensRange ∧
        HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b u Q := by
  obtain ⟨hk, p, hp, hQ, a, ha⟩ :=
    presentedAffineMarkedFamily_extends_on_annihilator (A := A) (e := e) (n := n) J u j f hj _hE b
  let V := ModuleCat.of R ((Fin e → S) ⧸ kernelEquiv P (presentedAffineSheafPoints J u).val)
  let k := annihilatorSupportι V ≫ j
  let M := (Scheme.Modules.pushforward k).obj (tilde (annihilatorSupportModule V))
  let Q : MarkedRelativeQuotPresentation f E n := ⟨M, p, hp, hQ⟩
  let _ : IsClosedImmersion k := hk
  let _ : M.IsQuasicoherent := hQ.quasiCoherent
  have hC : IsClosed (Set.range k) := k.isClosedEmbedding.isClosed_range
  let W : X.Opens := ⟨(Set.range k)ᶜ, hC.isOpen_compl⟩
  have hv : VanishesOn M W :=
    pushforward_vanishesOn_compl_of_range_subset k (tilde (annihilatorSupportModule V))
      (Set.range k) hC le_rfl
  have hd : Disjoint (Q.supportIdeal.support : Set X) (W : Set X) :=
    annihilatorSupport_disjoint_of_vanishes M hQ.finiteSections W fun U => hv U
  refine ⟨Q, ?_, a, ha⟩
  intro x hx
  by_contra hout
  have hn : x ∈ W := fun ⟨z, hz⟩ => hout ⟨annihilatorSupportι V z, hz⟩
  exact Set.disjoint_left.mp hd hx hn

include hj in
private theorem chartMark_exists
    (Q : MarkedRelativeQuotPresentation f E n)
    (_hQ : (Q.supportIdeal.support : Set X) ⊆ j.opensRange) :
    ∃ u : Points, HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b u Q := by
  let _ : Epi Q.hom := Q.epi
  let _ : Q.target.IsQuasicoherent := Q.isRelativeFamily.quasiCoherent
  exact presentedAffineMarkedFamily_of_supportedEpimorphism (A := A) (e := e) (n := n) J j f hj Q.hom Q.isRelativeFamily
    Q.supportIdeal.support Q.supportIdeal.support.isClosed _hQ
    (vanishesOn_compl_annihilatorSupport Q.target Q.isRelativeFamily.finiteSections) b

private theorem same_of_chartMarks {u : Points} {Q₁ Q₂ : MarkedRelativeQuotPresentation f E n}
    (h₁ : (Q₁.supportIdeal.support : Set X) ⊆ j.opensRange)
    (h₂ : (Q₂.supportIdeal.support : Set X) ⊆ j.opensRange)
    (h₁u : HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b u Q₁)
    (h₂u : HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b u Q₂) :
    Q₁.Same Q₂ := by
  obtain ⟨a, ha⟩ := h₁u
  obtain ⟨c, hc⟩ := h₂u
  refine MarkedRelativeQuotPresentation.same_of_marked_restriction j Q₁ Q₂ h₁ h₂
    (a ≪≫ c.symm) ?_
  change (Scheme.Modules.restrictFunctor j).map Q₁.hom ≫ a.hom ≫ c.inv = _
  rw [← Category.assoc, ha, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem chartMarks_eq_of_same {u v : Points} {Q₁ Q₂ : MarkedRelativeQuotPresentation f E n}
    (h₁ : HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b u Q₁)
    (h₂ : HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b v Q₂)
    (hQ : Q₁.Same Q₂) : u = v := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨c, hc⟩ := h₂
  obtain ⟨d, hd⟩ := hQ
  let F := Scheme.Modules.restrictFunctor j
  refine presentedAffineMarkedFamily_unique (A := A) (e := e) (n := n) J j Q₁.hom b a (F.mapIso d ≪≫ c) ha ?_
  change F.map Q₁.hom ≫ F.map d.hom ≫ c.hom = _
  rw [← F.map_comp_assoc, hd, hc]

variable [IsSeparated f] [E.IsQuasicoherent]
  (hE : ∀ W : X.affineOpens, Module.Finite Γ(X, W) Γ(E, W))

include hj hE in
private def chosenPresentation (u : Points) : MarkedRelativeQuotPresentation f E n :=
  (exists_supported_presentation (A := A) (e := e) (n := n) J j f hj b hE u).choose

private theorem chosenPresentation_spec (u : Points) :
    ((chosenPresentation (A := A) (e := e) (n := n) J j f hj b hE u).supportIdeal.support : Set X) ⊆ j.opensRange ∧
      HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b u
        (chosenPresentation (A := A) (e := e) (n := n) J j f hj b hE u) :=
  (exists_supported_presentation (A := A) (e := e) (n := n) J j f hj b hE u).choose_spec

include hj hE in
/-- Each affine point of the presented model classifies precisely one
marked family with its entire annihilator support inside the affine chart. -/
def presentedRelativeClassesEquiv :
    Points ≃ {Q : RelativeQuotClasses f E n // (Q.supportIdeal.support : Set X) ⊆ j.opensRange} :=
  Equiv.ofBijective
    (fun u => ⟨(chosenPresentation (A := A) (e := e) (n := n) J j f hj b hE u).classOf,
      (chosenPresentation_spec (A := A) (e := e) (n := n) J j f hj b hE u).1⟩) (by
    constructor
    · intro u v h
      exact chartMarks_eq_of_same (A := A) (e := e) (n := n) J j f b (chosenPresentation_spec (A := A) (e := e) (n := n) J j f hj b hE u).2
        (chosenPresentation_spec (A := A) (e := e) (n := n) J j f hj b hE v).2
        ((MarkedRelativeQuotPresentation.classOf_eq_iff _ _).mp (congrArg Subtype.val h))
    · rintro ⟨Q, hQ⟩
      revert hQ
      refine Quotient.inductionOn Q ?_
      intro Q₀ hP
      obtain ⟨u, hu⟩ := chartMark_exists (A := A) (e := e) (n := n) J j f hj b Q₀ hP
      refine ⟨u, Subtype.ext ((MarkedRelativeQuotPresentation.classOf_eq_iff _ _).mpr ?_)⟩
      exact same_of_chartMarks (A := A) (e := e) (n := n) J j f b (chosenPresentation_spec (A := A) (e := e) (n := n) J j f hj b hE u).1 hP
        (chosenPresentation_spec (A := A) (e := e) (n := n) J j f hj b hE u).2 hu)

/-- The affine classification recovers the original marked map for any
representative of the supported family. -/
theorem presentedRelativeClassesEquiv_classOf_eq_iff
    (u : Points) (Q : MarkedRelativeQuotPresentation f E n)
    (_hQ : (Q.supportIdeal.support : Set X) ⊆ j.opensRange) :
    (presentedRelativeClassesEquiv J j f hj b hE u).val = Q.classOf ↔
      HasPresentedChartMark (K := K) (A := A) (m := m) (e := e) (n := n) (E := E) J j f b u Q := by
  change (chosenPresentation (A := A) (e := e) (n := n) J j f hj b hE u).classOf = Q.classOf ↔ _
  rw [MarkedRelativeQuotPresentation.classOf_eq_iff]
  obtain ⟨hu, hmark⟩ := chosenPresentation_spec (A := A) (e := e) (n := n) J j f hj b hE u
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := hmark
    let F := Scheme.Modules.restrictFunctor j
    refine ⟨F.mapIso a.symm ≪≫ c, ?_⟩
    change F.map Q.hom ≫ F.map a.inv ≫ c.hom = _
    rw [← ha, F.map_comp, Category.assoc, ← F.map_comp_assoc a.hom a.inv, Iso.hom_inv_id a, F.map_id,
      Category.id_comp, hc]
  · exact same_of_chartMarks (A := A) (e := e) (n := n) J j f b hu _hQ hmark

end HilbertQuarter.QuotScheme

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest RelativeQuotRestriction

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
  {r e n : ℕ} {N : X.Modules} (A : FramedModel (q := q) N r e)
  (B : Type) [CommRing B] [Algebra K B]

local notation "Y" => CategoryTheory.Limits.pullback (Spec.algebraMap K B) q
local notation "E" =>
  Functor.obj (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.snd (Spec.algebraMap K B) q)) N

/-- The actual framed model classifies the marked families over an affine test
whose canonical support is inside the base-changed framed open. -/
def affinePointRelativeClassesEquiv [IsSeparated q] [SheafOfModules.IsQuasicoherent E]
    (hE : ∀ W : Scheme.affineOpens Y, Module.Finite Γ(Y, W) Γ(E, W)) :
    AffinePresentedPoints (A := B) (e := e) (n := n) A.J ≃
      {P : RelativeQuotValue q (Spec.algebraMap K B) N n //
        ((RelativeQuotClasses.supportIdeal P).support : Set ↥(Y : Scheme.{0})) ⊆
          ((A.baseChangeAmbientMap B).opensRange : Set ↥(Y : Scheme.{0}))} :=
  presentedRelativeClassesEquiv A.J (A.baseChangeAmbientMap B)
    (CategoryTheory.Limits.pullback.fst (Spec.algebraMap K B) q) (A.baseChangeAmbientMap_over B)
    (A.baseChangeAmbientTildeFrame B) hE

end HilbertQuarter.QuotScheme.FramedModel
