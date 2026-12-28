import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Restriction of marked quotients supported in an open subscheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace HilbertQuarter.RelativeQuotRestriction

universe u

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- A sheaf of modules vanishes on an open when its sections on every
subopen are zero. -/
def VanishesOn {Y : Scheme.{u}} (M : Y.Modules) (W : Y.Opens) : Prop :=
  ∀ V : Y.Opens, V ≤ W → Subsingleton Γ(M, V)

private theorem restriction_map_bijective_of_vanishes
    (M : Y.Modules) (I V U : Y.Opens) (hi : I ≤ U) (hv : V ≤ U) (hcover : U ≤ I ⊔ V)
    (hzero : VanishesOn M V) :
    Function.Bijective (M.presheaf.map (homOfLE hi).op) := by
  let F : TopCat.Sheaf Ab Y := ⟨M.presheaf,M.isSheaf⟩
  constructor
  · intro x y h
    exact F.eq_of_locally_eq₂ (homOfLE hi) (homOfLE hv) hcover x y h
      ((hzero V le_rfl).allEq _ _)
  · intro x
    let D : Bool → Y.Opens := fun b => if b then I else V
    let hD (b : Bool) : D b ⟶ U := homOfLE (by cases b <;> assumption)
    let s (b : Bool) : Γ(M, D b) := by
      cases b
      · exact 0
      · exact x
    have hcov : U ≤ ⨆ b, D b := hcover.trans
      (sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl))
    have hs : TopCat.Presheaf.IsCompatible F.obj D s := by
      intro a b
      cases a <;> cases b
      · rfl
      · exact (hzero (V ⊓ I) inf_le_left).allEq _ _
      · exact (hzero (I ⊓ V) inf_le_right).allEq _ _
      · rfl
    obtain ⟨y,hy,_⟩ := F.existsUnique_gluing' D U hD hcov s hs
    exact ⟨y,hy true⟩

/-- A sheaf which vanishes on the second member of an open cover is
recovered by pushing forward its restriction to the first. -/
theorem isIso_restrictUnit_of_vanishes (M : Y.Modules) (W : Y.Opens)
    (hcover : j.opensRange ⊔ W = ⊤) (hzero : VanishesOn M W) :
    IsIso ((Scheme.Modules.restrictAdjunction j).unit.app M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [Scheme.Modules.restrictAdjunction_unit_app_app, ConcreteCategory.isIso_iff_bijective]
  apply restriction_map_bijective_of_vanishes M (j ''ᵁ j ⁻¹ᵁ U) (W ⊓ U) U
    (j.image_preimage_le U) inf_le_right
  · rw [j.image_preimage_eq_opensRange_inf, ← inf_sup_right, hcover, top_inf_eq]
  · intro V hV
    exact hzero V (hV.trans inf_le_left)

/-- A sheaf with support contained in the image of an open immersion is
the pushforward of its restriction. Here support means vanishing on the
open complement of the given closed subset. -/
def restrictPushforwardIsoOfClosedSupport (M : Y.Modules) (C : Set Y)
    (hC : IsClosed C) (hinside : C ⊆ j.opensRange)
    (hzero : VanishesOn M ⟨Cᶜ,hC.isOpen_compl⟩) :
    M ≅ (Scheme.Modules.pushforward j).obj (M.restrict j) := by
  let W : Y.Opens := ⟨Cᶜ,hC.isOpen_compl⟩
  have hcover : j.opensRange ⊔ W = ⊤ := by
    apply top_unique
    intro y _
    by_cases h : y ∈ C
    · exact Or.inl (hinside h)
    · exact Or.inr h
  let : IsIso ((Scheme.Modules.restrictAdjunction j).unit.app M) :=
    isIso_restrictUnit_of_vanishes j M W hcover hzero
  exact asIso ((Scheme.Modules.restrictAdjunction j).unit.app M)

/-- The restrictions of two marked quotients supported in the given open
are isomorphic precisely when the original marked quotients are isomorphic.
This direction extends an isomorphism from the open. -/
theorem markedQuotient_same_of_restrict (E M N : Y.Modules)
    (p : E ⟶ M) (q : E ⟶ N) (C : Set Y) (hC : IsClosed C) (hinside : C ⊆ j.opensRange)
    (hM : VanishesOn M ⟨Cᶜ,hC.isOpen_compl⟩)
    (hN : VanishesOn N ⟨Cᶜ,hC.isOpen_compl⟩)
    (e : M.restrict j ≅ N.restrict j)
    (he : (Scheme.Modules.restrictFunctor j).map p ≫ e.hom =
      (Scheme.Modules.restrictFunctor j).map q) :
    ∃ a : M ≅ N, p ≫ a.hom = q := by
  let A := Scheme.Modules.restrictAdjunction j
  let G := Scheme.Modules.pushforward j
  let iM := restrictPushforwardIsoOfClosedSupport j M C hC hinside hM
  let iN := restrictPushforwardIsoOfClosedSupport j N C hC hinside hN
  have iMh : iM.hom = A.unit.app M := rfl
  have iNh : iN.hom = A.unit.app N := rfl
  let a := iM ≪≫ G.mapIso e ≪≫ iN.symm
  refine ⟨a,(cancel_mono iN.hom).mp ?_⟩
  change (p ≫ iM.hom ≫ G.map e.hom ≫ iN.inv) ≫ iN.hom = q ≫ iN.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [iMh,iNh]
  have hp : p ≫ A.unit.app M =
      A.unit.app E ≫ G.map ((Scheme.Modules.restrictFunctor j).map p) := A.unit.naturality p
  have hq : q ≫ A.unit.app N =
      A.unit.app E ≫ G.map ((Scheme.Modules.restrictFunctor j).map q) := A.unit.naturality q
  rw [← Category.assoc p, hp,Category.assoc,← G.map_comp,he,← hq]

/-- A pushforward from a closed support vanishes on the open complement. -/
theorem pushforward_vanishesOn_compl_of_range_subset {Z : Scheme.{u}} (k : Z ⟶ Y)
    (M : Z.Modules) (C : Set Y) (hC : IsClosed C) (hk : Set.range k ⊆ C) :
    VanishesOn ((Scheme.Modules.pushforward k).obj M) ⟨Cᶜ,hC.isOpen_compl⟩ := by
  intro U hU
  have hempty : k ⁻¹ᵁ U = ⊥ := bot_unique fun z hz =>
    (hU hz) (hk ⟨z,rfl⟩)
  change Subsingleton Γ(M, k ⁻¹ᵁ U)
  rw [hempty]
  refine ⟨fun x y => M.isSheaf.section_ext fun z hz => ?_⟩
  exact False.elim hz

/-- A marked quotient carried by a closed subscheme contained in the open
is recovered from its restriction, with its marked map. -/
theorem markedQuotient_same_of_restrict_closed_images
    {Z T : Scheme.{u}} (k : Z ⟶ Y) (l : T ⟶ Y) [IsClosedImmersion k] [IsClosedImmersion l]
    (hk : Set.range k ⊆ j.opensRange) (hl : Set.range l ⊆ j.opensRange)
    (E : Y.Modules) (M : Z.Modules) (N : T.Modules)
    (p : E ⟶ (Scheme.Modules.pushforward k).obj M)
    (q : E ⟶ (Scheme.Modules.pushforward l).obj N)
    (e : ((Scheme.Modules.pushforward k).obj M).restrict j ≅
      ((Scheme.Modules.pushforward l).obj N).restrict j)
    (he : (Scheme.Modules.restrictFunctor j).map p ≫ e.hom =
      (Scheme.Modules.restrictFunctor j).map q) :
    ∃ a : (Scheme.Modules.pushforward k).obj M ≅ (Scheme.Modules.pushforward l).obj N,
      p ≫ a.hom = q := by
  let C : Set Y := Set.range k ∪ Set.range l
  have hC : IsClosed C := k.isClosedEmbedding.isClosed_range.union
    l.isClosedEmbedding.isClosed_range
  exact markedQuotient_same_of_restrict j E _ _ p q C hC (Set.union_subset hk hl)
    (pushforward_vanishesOn_compl_of_range_subset k M C hC Set.subset_union_left)
    (pushforward_vanishesOn_compl_of_range_subset l N C hC Set.subset_union_right) e he

end HilbertQuarter.RelativeQuotRestriction
