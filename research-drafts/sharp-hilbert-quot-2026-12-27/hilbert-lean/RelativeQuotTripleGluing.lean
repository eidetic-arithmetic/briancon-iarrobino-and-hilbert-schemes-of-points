import RelativeQuotTripleCover
import RelativeQuotPrincipalCocycle

/-! # The cocycle on the full triple overlap of framed Quot charts -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (A B C : FramedModel (q := q) N r e) (n : ℕ)

/-- The open in the first Quot model whose support lies in all three ambient models. -/
abbrev FramedModel.tripleOverlap : (A.toAmbientModel.scheme (e := e) (n := n)).Opens := (A.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel) ⊓ (A.toAmbientModel.overlap (e := e) (n := n) C.toAmbientModel)

private abbrev TriplePrincipal := {c : Pol K A.a × Pol K B.a × Pol K C.a //
  A.toAmbientModel.principal c.1 = B.toAmbientModel.principal c.2.1 ∧
    A.toAmbientModel.principal c.1 = C.toAmbientModel.principal c.2.2}

private abbrev firstPatch (c : TriplePrincipal A B C) := principalSupportOpen (e := e) (n := n) A.J c.val.1
private abbrev secondPatch (c : TriplePrincipal A B C) := principalSupportOpen (e := e) (n := n) B.J c.val.2.1

private theorem firstPatch_le (c : TriplePrincipal A B C) :
    firstPatch A B C n c ≤ A.tripleOverlap B C n :=
  le_inf (A.principalSupportOpen_le_overlap B n c.property.1)
    (A.principalSupportOpen_le_overlap C n c.property.2)

private theorem secondPatch_le (c : TriplePrincipal A B C) :
    secondPatch A B C n c ≤ B.tripleOverlap A C n :=
  le_inf (B.principalSupportOpen_le_overlap A n c.property.1.symm)
    (B.principalSupportOpen_le_overlap C n (c.property.1.symm.trans c.property.2))

private abbrev firstPatchInclusion (c : TriplePrincipal A B C) :=
  (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE (firstPatch_le A B C n c)

private def tripleSupportCover : (A.tripleOverlap B C n).toScheme.OpenCover.{0} where
  I₀ := TriplePrincipal A B C
  X c := firstPatch A B C n c
  f c := firstPatchInclusion A B C n c
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,inferInstance⟩
    intro y
    have hy := y.property
    change y.val ∈ (A.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel) ⊓ (A.toAmbientModel.overlap (e := e) (n := n) C.toAmbientModel) at hy
    rw [← A.toAmbientModel.commonOpens_three_eq_overlap B.toAmbientModel C.toAmbientModel] at hy
    obtain ⟨c,hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    refine ⟨c,⟨⟨y.val,hc⟩,?_⟩⟩
    apply Subtype.ext
    exact Scheme.homOfLE_apply (firstPatch_le A B C n c) ⟨y.val,hc⟩

private def firstToSecond : (A.tripleOverlap B C n).toScheme ⟶ B.toAmbientModel.scheme (e := e) (n := n) :=
  (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE
    (show A.tripleOverlap B C n ≤ A.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel from inf_le_left) ≫
    (A.overlapIso B n).hom ≫ (B.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel).ι

private theorem firstPatch_to_second (c : TriplePrincipal A B C) :
    firstPatchInclusion A B C n c ≫ firstToSecond A B C n =
      (A.principalQuotIso B c.property.1 n).hom ≫ (secondPatch A B C n c).ι := by
  change (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE (firstPatch_le A B C n c) ≫
      ((A.toAmbientModel.scheme (e := e) (n := n)).homOfLE
  (show A.tripleOverlap B C n ≤ A.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel from inf_le_left) ≫
        (A.overlapIso B n).hom ≫ (B.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel).ι) = _
  rw [← Category.assoc ((A.toAmbientModel.scheme (e := e) (n := n)).homOfLE (firstPatch_le A B C n c)),Scheme.homOfLE_homOfLE,
    A.overlapIso_hom_principal_assoc B n c.property.1,Scheme.homOfLE_ι]

private theorem firstToSecond_range :
    Set.range (firstToSecond A B C n) ⊆ Set.range (B.tripleOverlap A C n).ι := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨c,u,hu⟩ := (tripleSupportCover A B C n).exists_eq x
  change TriplePrincipal A B C at c
  change firstPatch A B C n c at u
  let v : secondPatch A B C n c := (A.principalQuotIso B c.property.1 n).hom u
  refine ⟨⟨v.val,secondPatch_le A B C n c v.property⟩,?_⟩
  have hpoint : firstPatchInclusion A B C n c u = x := hu
  have hComp := congrArg (fun p : (firstPatch A B C n c).toScheme ⟶
    B.toAmbientModel.scheme (e := e) (n := n) => p u) (firstPatch_to_second A B C n c)
  change firstToSecond A B C n (firstPatchInclusion A B C n c u) = v.val at hComp
  exact hComp.symm.trans (congrArg (fun y => firstToSecond A B C n y) hpoint)

/-- The first pair-overlap isomorphism carries the first triple overlap
into the second triple overlap. -/
def FramedModel.tripleOverlapMap : (A.tripleOverlap B C n).toScheme ⟶ (B.tripleOverlap A C n).toScheme :=
  IsOpenImmersion.lift (B.tripleOverlap A C n).ι (firstToSecond A B C n) (firstToSecond_range A B C n)

@[reassoc]
theorem FramedModel.tripleOverlapMap_ι :
    A.tripleOverlapMap B C n ≫ (B.tripleOverlap A C n).ι =
      (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE
        (show A.tripleOverlap B C n ≤ A.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel from inf_le_left) ≫
        (A.overlapIso B n).hom ≫ (B.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel).ι :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc]
private theorem triplePatchMap (c : TriplePrincipal A B C) :
    firstPatchInclusion A B C n c ≫ A.tripleOverlapMap B C n =
      (A.principalQuotIso B c.property.1 n).hom ≫ (B.toAmbientModel.scheme (e := e) (n := n)).homOfLE (secondPatch_le A B C n c) := by
  apply (cancel_mono (B.tripleOverlap A C n).ι).mp
  rw [Category.assoc,FramedModel.tripleOverlapMap_ι,Category.assoc,Scheme.homOfLE_ι]
  exact firstPatch_to_second A B C n c

/-- On the full triple overlap, the direct transition to the third model
agrees with the transition through the second model. -/
theorem FramedModel.overlapIso_trans_on_triple :
    A.tripleOverlapMap B C n ≫
        (B.toAmbientModel.scheme (e := e) (n := n)).homOfLE
          (show B.tripleOverlap A C n ≤ B.toAmbientModel.overlap (e := e) (n := n) C.toAmbientModel from inf_le_right) ≫
          (B.overlapIso C n).hom ≫ (C.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel).ι =
      (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE
        (show A.tripleOverlap B C n ≤ A.toAmbientModel.overlap (e := e) (n := n) C.toAmbientModel from inf_le_right) ≫
        (A.overlapIso C n).hom ≫ (C.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel).ι := by
  apply (tripleSupportCover A B C n).hom_ext
  change ∀ c : TriplePrincipal A B C, firstPatchInclusion A B C n c ≫
      (A.tripleOverlapMap B C n ≫ _ ≫ (B.overlapIso C n).hom ≫ _) =
    firstPatchInclusion A B C n c ≫ (_ ≫ (A.overlapIso C n).hom ≫ _)
  intro c
  rw [triplePatchMap_assoc,Scheme.homOfLE_homOfLE_assoc,
    ← Category.assoc (firstPatchInclusion A B C n c),
    Scheme.homOfLE_homOfLE]
  exact A.overlapIso_principal_trans_ι B C c.property.1 (c.property.1.symm.trans c.property.2) n

end HilbertQuarter.QuotScheme
