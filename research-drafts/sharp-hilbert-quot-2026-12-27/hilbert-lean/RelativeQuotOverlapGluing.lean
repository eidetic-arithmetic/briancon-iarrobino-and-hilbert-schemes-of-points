import RelativeQuotFrameRefinement
import RelativeQuotSupport
import QuotSupportGluing

/-! # Gluing the full framed overlaps from their principal support opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical

namespace HilbertQuarter

private theorem liftIntersection {S X : Scheme.{0}} {U V W : X.Opens}
    (hW : W = U ⊓ V) (a : S ⟶ U) (b : S ⟶ V) (h : a ≫ U.ι = b ≫ V.ι) :
    ∃ c : S ⟶ W, c ≫ X.homOfLE (hW.le.trans inf_le_left) = a ∧
      c ≫ X.homOfLE (hW.le.trans inf_le_right) = b := by
  have hRange : Set.range (a ≫ U.ι) ⊆ Set.range W.ι := by
    rintro _ ⟨x,rfl⟩
    have he : (a x).val = (b x).val := congrArg (fun f : S ⟶ X => f x) h
    have hx : (a x).val ∈ W := hW.symm ▸ show (a x).val ∈ U ⊓ V from
      ⟨(a x).property,he.symm ▸ (b x).property⟩
    exact ⟨⟨_,hx⟩,rfl⟩
  let c := IsOpenImmersion.lift W.ι (a ≫ U.ι) hRange
  have hc : c ≫ W.ι = a ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨c,?_,?_⟩
  · apply (cancel_mono U.ι).mp
    simpa only [Category.assoc,Scheme.homOfLE_ι] using hc
  · apply (cancel_mono V.ι).mp
    simpa only [Category.assoc,Scheme.homOfLE_ι] using hc.trans h

private theorem intersectionAgreement {S X Y : Scheme.{0}}
    {U₁ U₂ U : X.Opens} {V₁ V₂ V : Y.Opens}
    (hU : U = U₁ ⊓ U₂) (hV : V = V₁ ⊓ V₂)
    (e : U.toScheme ⟶ V.toScheme) (e₁ : U₁.toScheme ⟶ V₁.toScheme)
    (e₂ : U₂.toScheme ⟶ V₂.toScheme)
    (h₁ : X.homOfLE (hU.le.trans inf_le_left) ≫ e₁ = e ≫ Y.homOfLE (hV.le.trans inf_le_left))
    (h₂ : X.homOfLE (hU.le.trans inf_le_right) ≫ e₂ = e ≫ Y.homOfLE (hV.le.trans inf_le_right))
    (a : S ⟶ U₁) (b : S ⟶ U₂) (h : a ≫ U₁.ι = b ≫ U₂.ι) :
    a ≫ e₁ ≫ V₁.ι = b ≫ e₂ ≫ V₂.ι := by
  obtain ⟨c,hc₁,hc₂⟩ := liftIntersection hU a b h
  rw [← hc₁,← hc₂,Category.assoc c,Category.assoc c]
  simp only [← Category.assoc (X.homOfLE _),h₁,h₂,Category.assoc,Scheme.homOfLE_ι]

private theorem inverseCompatibility {S₁ S₂ T₁ T₂ : Scheme.{0}}
    (e : S₁ ≅ T₁) (e' : S₂ ≅ T₂) (f : S₁ ⟶ S₂) (g : T₁ ⟶ T₂)
    (h : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  apply (cancel_mono e'.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,h,Iso.inv_hom_id_assoc]

private theorem patchAgreement {S X Y : Scheme.{0}}
    {U₁ U₂ U : X.Opens} {V₁ V₂ V : Y.Opens}
    (hU : U = U₁ ⊓ U₂) (hV : V = V₁ ⊓ V₂)
    (e : U.toScheme ≅ V.toScheme) (e₁ : U₁.toScheme ≅ V₁.toScheme)
    (e₂ : U₂.toScheme ≅ V₂.toScheme)
    (h₁ : X.homOfLE (hU.le.trans inf_le_left) ≫ e₁.hom =
      e.hom ≫ Y.homOfLE (hV.le.trans inf_le_left))
    (h₂ : X.homOfLE (hU.le.trans inf_le_right) ≫ e₂.hom =
      e.hom ≫ Y.homOfLE (hV.le.trans inf_le_right))
    (a : S ⟶ U₁) (b : S ⟶ U₂) :
    a ≫ U₁.ι = b ≫ U₂.ι ↔ a ≫ e₁.hom ≫ V₁.ι = b ≫ e₂.hom ≫ V₂.ι := by
  constructor
  · exact intersectionAgreement hU hV e.hom e₁.hom e₂.hom h₁ h₂ a b
  · intro h
    have he := intersectionAgreement hV hU e.inv e₁.inv e₂.inv
      (inverseCompatibility _ _ _ _ h₁) (inverseCompatibility _ _ _ _ h₂)
      (a ≫ e₁.hom) (b ≫ e₂.hom) (by simpa only [Category.assoc] using h)
    simpa only [Category.assoc,Iso.hom_inv_id_assoc] using he

set_option maxHeartbeats 650000 in
private def isoOfMatchingOpens {I : Type} {X Y : Scheme.{0}}
    (U : I → X.Opens) (V : I → Y.Opens) (E : ∀ i, (U i).toScheme ≅ (V i).toScheme)
    (h : ∀ (S : CommRingCat.{0}) (i j : I) (a : Spec S ⟶ U i) (b : Spec S ⟶ U j),
      a ≫ (U i).ι = b ≫ (U j).ι ↔ a ≫ (E i).hom ≫ (V i).ι = b ≫ (E j).hom ≫ (V j).ι) :
    {F : (⨆ i, U i).toScheme ≅ (⨆ i, V i).toScheme // ∀ i,
      X.homOfLE (le_iSup U i) ≫ F.hom = (E i).hom ≫ Y.homOfLE (le_iSup V i)} := by
  let left (i : I) := X.homOfLE (le_iSup U i)
  let right (i : I) := Y.homOfLE (le_iSup V i)
  let C := Scheme.Opens.iSupOpenCover U
  let D := Scheme.Opens.iSupOpenCover V
  let F (i : I) := (E i).hom ≫ right i
  let G (i : I) := (E i).inv ≫ left i
  let ιU := (⨆ i, U i).ι
  let ιV := (⨆ i, V i).ι
  have hu {S : CommRingCat.{0}} (i : I) (a : Spec S ⟶ U i) :
      (a ≫ left i) ≫ ιU = a ≫ (U i).ι :=
    (Category.assoc _ _ _).trans (congrArg (fun f : (U i).toScheme ⟶ X => a ≫ f)
      (Scheme.homOfLE_ι X (le_iSup U i)))
  have hv {S : CommRingCat.{0}} (i : I) (a : Spec S ⟶ U i) :
      (a ≫ F i) ≫ ιV = a ≫ (E i).hom ≫ (V i).ι := by
    change (a ≫ (E i).hom ≫ right i) ≫ ιV = _
    rw [Category.assoc a,Category.assoc (E i).hom]
    exact congrArg (fun f : (V i).toScheme ⟶ Y => a ≫ (E i).hom ≫ f)
      (Scheme.homOfLE_ι Y (le_iSup V i))
  have he (S : CommRingCat.{0}) (i j : I) (a : Spec S ⟶ U i) (b : Spec S ⟶ U j) :
      a ≫ left i = b ≫ left j ↔ a ≫ F i = b ≫ F j := by
    constructor
    · intro hab
      have hab' := (hu i a).symm.trans (((cancel_mono ιU).mpr hab).trans (hu j b))
      exact (cancel_mono ιV).mp ((hv i a).trans (((h S i j a b).mp hab').trans (hv j b).symm))
    · intro hab
      have hab' := (hv i a).symm.trans (((cancel_mono ιV).mpr hab).trans (hv j b))
      exact (cancel_mono ιU).mp ((hu i a).trans (((h S i j a b).mpr hab').trans (hu j b).symm))
  have hg (S : CommRingCat.{0}) (i j : I) (a : Spec S ⟶ V i) (b : Spec S ⟶ V j)
      (hab : a ≫ right i = b ≫ right j) : a ≫ G i = b ≫ G j := by
    have hab' : (a ≫ (E i).inv) ≫ F i = (b ≫ (E j).inv) ≫ F j := by
      simpa only [F,Category.assoc,Iso.inv_hom_id_assoc] using hab
    simpa only [G,Category.assoc] using (he S i j (a ≫ (E i).inv) (b ≫ (E j).inv)).mpr hab'
  let agree (S : CommRingCat.{0}) (i j : I) (a : Spec S ⟶ U i) (b : Spec S ⟶ U j) :=
    (he S i j a b).mp
  let toY := glueOnAffineTests C F agree
  let toX := glueOnAffineTests D G hg
  have hToY (i : I) : left i ≫ toY = F i := comp_glueOnAffineTests C F agree i
  have hToX (i : I) : right i ≫ toX = G i := comp_glueOnAffineTests D G hg i
  refine ⟨⟨toY,toX,?_,?_⟩,?_⟩
  · apply C.hom_ext
    change ∀ i : I, left i ≫ (toY ≫ toX) = left i ≫ 𝟙 _
    intro i
    rw [← Category.assoc,hToY,Category.comp_id]
    change ((E i).hom ≫ right i) ≫ toX = _
    simp only [Category.assoc,hToX,G,Iso.hom_inv_id_assoc]
  · apply D.hom_ext
    change ∀ i : I, right i ≫ (toX ≫ toY) = right i ≫ 𝟙 _
    intro i
    rw [← Category.assoc,hToX,Category.comp_id]
    change ((E i).inv ≫ left i) ≫ toY = _
    simp only [Category.assoc,hToY,F,Iso.inv_hom_id_assoc]
  · exact hToY

namespace QuotScheme
open AffineTest PolyModule

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (A B : FramedModel (q := q) N r e)

private abbrev CommonPrincipal := {c : Pol K A.a × Pol K B.a //
  A.toAmbientModel.principal c.1 = B.toAmbientModel.principal c.2}

private def CommonPrincipal.swap (c : CommonPrincipal A B) : CommonPrincipal B A :=
  ⟨(c.val.2,c.val.1),c.property.symm⟩

private def CommonPrincipal.mul (c d : CommonPrincipal A B) : CommonPrincipal A B :=
  ⟨(c.val.1*d.val.1,c.val.2*d.val.2),
    A.toAmbientModel.common_principal_mul B.toAmbientModel c.property d.property⟩

private abbrev leftOpen (n : ℕ) (c : CommonPrincipal A B) :=
  principalSupportOpen (e := e) (n := n) A.J c.val.1

private abbrev rightOpen (n : ℕ) (c : CommonPrincipal A B) :=
  principalSupportOpen (e := e) (n := n) B.J c.val.2

private theorem leftOpen_mul (n : ℕ) (c d : CommonPrincipal A B) :
    leftOpen A B n (CommonPrincipal.mul A B c d) = leftOpen A B n c ⊓ leftOpen A B n d :=
  principalSupportOpen_mul A.J _ _

private theorem rightOpen_mul (n : ℕ) (c d : CommonPrincipal A B) :
    rightOpen A B n (CommonPrincipal.mul A B c d) = rightOpen A B n c ⊓ rightOpen A B n d :=
  principalSupportOpen_mul B.J _ _

private theorem leftUnion_eq (n : ℕ) :
    (⨆ c, leftOpen A B n c) = A.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel :=
  A.toAmbientModel.commonOpens_eq_overlap B.toAmbientModel

private theorem rightUnion_eq (n : ℕ) :
    (⨆ c, rightOpen A B n c) = B.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel := by
  rw [← B.toAmbientModel.commonOpens_eq_overlap A.toAmbientModel]
  apply le_antisymm <;> apply iSup_le
  · intro c
    exact le_iSup_of_le (CommonPrincipal.swap A B c) le_rfl
  · intro c
    exact le_iSup_of_le (CommonPrincipal.swap B A c) le_rfl

private abbrev patchIso (n : ℕ) (c : CommonPrincipal A B) := A.principalQuotIso B c.property n

private theorem patchRefine (n : ℕ) (c k : CommonPrincipal A B)
    (hA : A.toAmbientModel.principal k.val.1 ≤ A.toAmbientModel.principal c.val.1)
    (hB : B.toAmbientModel.principal k.val.2 ≤ B.toAmbientModel.principal c.val.2)
    (u : leftOpen A B n k ≤ leftOpen A B n c)
    (v : rightOpen A B n k ≤ rightOpen A B n c) :
    _root_.AlgebraicGeometry.Scheme.homOfLE _ u ≫ (patchIso A B n c).hom =
      (patchIso A B n k).hom ≫ _root_.AlgebraicGeometry.Scheme.homOfLE _ v :=
  A.principalQuotIso_refine_actual B c.property k.property
    (A.toAmbientModel.basicOpen_le_of_principal_le hA)
    (B.toAmbientModel.basicOpen_le_of_principal_le hB)

private theorem principalPatchAgreement (n : ℕ) (S : CommRingCat.{0})
    (c d : CommonPrincipal A B) (a : Spec S ⟶ leftOpen A B n c) (b : Spec S ⟶ leftOpen A B n d) :
    a ≫ (leftOpen A B n c).ι = b ≫ (leftOpen A B n d).ι ↔
      a ≫ (patchIso A B n c).hom ≫ (rightOpen A B n c).ι =
        b ≫ (patchIso A B n d).hom ≫ (rightOpen A B n d).ι := by
  refine patchAgreement (leftOpen_mul A B n c d) (rightOpen_mul A B n c d)
    (patchIso A B n (CommonPrincipal.mul A B c d)) (patchIso A B n c) (patchIso A B n d) ?_ ?_ a b
  · apply patchRefine A B n c (CommonPrincipal.mul A B c d)
    · change A.toAmbientModel.principal (c.val.1*d.val.1) ≤ _
      rw [AmbientModel.principal_mul]
      exact inf_le_left
    · change B.toAmbientModel.principal (c.val.2*d.val.2) ≤ _
      rw [AmbientModel.principal_mul]
      exact inf_le_left
  · apply patchRefine A B n d (CommonPrincipal.mul A B c d)
    · change A.toAmbientModel.principal (c.val.1*d.val.1) ≤ _
      rw [AmbientModel.principal_mul]
      exact inf_le_right
    · change B.toAmbientModel.principal (c.val.2*d.val.2) ≤ _
      rw [AmbientModel.principal_mul]
      exact inf_le_right

private def commonSupportIso (n : ℕ) :=
  isoOfMatchingOpens (leftOpen A B n) (rightOpen A B n) (patchIso A B n)
    (principalPatchAgreement A B n)

/-- The isomorphisms on common principal support opens glue to an
isomorphism between the full overlaps of the two framed models. -/
def FramedModel.overlapIso (n : ℕ) :
    (A.toAmbientModel.overlap (e := e) (n := n) B.toAmbientModel).toScheme ≅
      (B.toAmbientModel.overlap (e := e) (n := n) A.toAmbientModel).toScheme :=
  ((A.toAmbientModel.scheme (e := e) (n := n)).isoOfEq (leftUnion_eq A B n)).symm ≪≫
    (commonSupportIso A B n).val ≪≫
      (B.toAmbientModel.scheme (e := e) (n := n)).isoOfEq (rightUnion_eq A B n)

/-- Every common principal support open is contained in the full overlap. -/
theorem FramedModel.principalSupportOpen_le_overlap (n : ℕ) {g : Pol K A.a} {h : Pol K B.a}
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h) :
    principalSupportOpen (e := e) (n := n) A.J g ≤ A.toAmbientModel.overlap B.toAmbientModel :=
  (le_iSup (leftOpen A B n) (⟨(g,h),H⟩ : CommonPrincipal A B)).trans (leftUnion_eq A B n).le

/-- On every common principal patch, the full overlap isomorphism is the
principal-support isomorphism of the two genuine restricted frames. -/
@[reassoc]
theorem FramedModel.overlapIso_hom_principal (n : ℕ) {g : Pol K A.a} {h : Pol K B.a}
    (H : A.toAmbientModel.principal g = B.toAmbientModel.principal h) :
    (A.toAmbientModel.scheme (e := e) (n := n)).homOfLE (A.principalSupportOpen_le_overlap B n H) ≫
        (A.overlapIso B n).hom = (A.principalQuotIso B H n).hom ≫
      (B.toAmbientModel.scheme (e := e) (n := n)).homOfLE (B.principalSupportOpen_le_overlap A n H.symm) := by
  let c : CommonPrincipal A B := ⟨(g,h),H⟩
  let Q₁ := A.toAmbientModel.scheme (e := e) (n := n)
  let Q₂ := B.toAmbientModel.scheme (e := e) (n := n)
  let inclusion₁ := Q₁.homOfLE (A.principalSupportOpen_le_overlap B n H)
  let inclusion₂ := Q₂.homOfLE (B.principalSupportOpen_le_overlap A n H.symm)
  have h₁ : inclusion₁ ≫ (Q₁.isoOfEq (leftUnion_eq A B n)).inv = Q₁.homOfLE (le_iSup (leftOpen A B n) c) := by
    rw [Scheme.isoOfEq_inv,Scheme.homOfLE_homOfLE]
  have h₂ : Q₂.homOfLE (le_iSup (rightOpen A B n) c) ≫ (Q₂.isoOfEq (rightUnion_eq A B n)).hom = inclusion₂ := by
    rw [Scheme.isoOfEq_hom,Scheme.homOfLE_homOfLE]
  have hF := (commonSupportIso A B n).property c
  change inclusion₁ ≫ ((Q₁.isoOfEq (leftUnion_eq A B n)).inv ≫
    (commonSupportIso A B n).val.hom ≫ (Q₂.isoOfEq (rightUnion_eq A B n)).hom) =
      (A.principalQuotIso B H n).hom ≫ inclusion₂
  rw [← Category.assoc inclusion₁,h₁,← Category.assoc,hF,Category.assoc,h₂]

end QuotScheme
end HilbertQuarter
