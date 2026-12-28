import RelativeQuotFramedAtlas

/-! # Structure morphism of the glued framed Quot scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 2048

namespace HilbertQuarter.QuotScheme

open AffineTest Overlap PolyModule

private theorem hom_ext_on_covering_subopens {I : Type} {S T : Scheme.{0}}
    (U : I → S.Opens) (V : S.Opens) (hcover : (⨆ i, U i) = V)
    {a b : V.toScheme ⟶ T}
    (h : ∀ i, S.homOfLE ((le_iSup U i).trans hcover.le) ≫ a =
      S.homOfLE ((le_iSup U i).trans hcover.le) ≫ b) : a = b := by
  let E := S.isoOfEq hcover
  apply (cancel_epi E.hom).mp
  apply (Scheme.Opens.iSupOpenCover U).hom_ext
  intro i
  change S.homOfLE (le_iSup U i) ≫ E.hom ≫ a =
    S.homOfLE (le_iSup U i) ≫ E.hom ≫ b
  simpa only [E, Scheme.isoOfEq_hom, Scheme.homOfLE_homOfLE_assoc] using h i

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (A B : FramedModel (q := q) N r e) (n : ℕ)

local notation:max "Q[" A "]" => AmbientModel.scheme (e := e) (n := n) (FramedModel.toAmbientModel A)
local notation:max "U[" A "," B "]" => AmbientModel.overlap (e := e) (n := n)
  (FramedModel.toAmbientModel A) (FramedModel.toAmbientModel B)

/-- The structure map to the ground field on a single framed Quot chart. -/
abbrev FramedModel.quotChartBase : Q[A] ⟶ affine K :=
  (presentedConditions (e := e) (n := n) A.J).cutBase

/-- The framed transitions preserve the chart structure maps on the whole overlap. -/
@[reassoc]
theorem FramedModel.overlapIso_hom_base :
    (A.overlapIso B n).hom ≫ U[B,A].ι ≫ B.quotChartBase n =
      U[A,B].ι ≫ A.quotChartBase n := by
  let I := {c : Pol K A.a × Pol K B.a //
    A.toAmbientModel.principal c.1 = B.toAmbientModel.principal c.2}
  let V (c : I) : (Q[A]).Opens := principalSupportOpen (e := e) (n := n) A.J c.val.1
  have hcover : (⨆ c, V c) = U[A,B] :=
    A.toAmbientModel.commonOpens_eq_overlap B.toAmbientModel
  apply hom_ext_on_covering_subopens V U[A,B] hcover
  intro c
  change (Q[A]).homOfLE (A.principalSupportOpen_le_overlap B n c.property) ≫
      (A.overlapIso B n).hom ≫ U[B,A].ι ≫ B.quotChartBase n =
    (Q[A]).homOfLE (A.principalSupportOpen_le_overlap B n c.property) ≫
      U[A,B].ι ≫ A.quotChartBase n
  rw [A.overlapIso_hom_principal_assoc B n c.property]
  simp only [Scheme.homOfLE_ι_assoc]
  exact principalSupportTransition_base (n := n) (A.overlapRingEquiv B c.property)
    (A.overlapMatrix B c.property)

/-- The glued framed Quot scheme is a scheme over the ground field. -/
def framedQuotBase :
    (framedQuotGlueData (q := q) (N := N) (r := r) (e := e) n).glued ⟶ affine K := by
  fapply Multicoequalizer.desc
  · exact fun A => A.quotChartBase n
  rintro ⟨A, B⟩
  change U[A,B].ι ≫ A.quotChartBase n =
    ((A.overlapIso B n).hom ≫ U[B,A].ι) ≫ B.quotChartBase n
  rw [Category.assoc]
  exact (A.overlapIso_hom_base B n).symm

/-- The global structure map restricts to the given map on every framed chart. -/
@[reassoc (attr := simp)]
theorem framedQuot_ι_base (A : FramedModel (q := q) N r e) :
    (framedQuotGlueData (q := q) (N := N) (r := r) (e := e) n).ι A ≫
      framedQuotBase (q := q) (N := N) (r := r) (e := e) n = A.quotChartBase n :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- On a normalized affine patch the base map is induced by the coefficient algebra. -/
@[reassoc (attr := simp)]
theorem framedQuot_cutPatch_ι_base (A : FramedModel (q := q) N r e)
    (i : Index A.a e n) :
    (presentedConditions A.J).cutPatch i ≫
        (framedQuotGlueData (q := q) (N := N) (r := r) (e := e) n).ι A ≫
        framedQuotBase (q := q) (N := N) (r := r) (e := e) n =
      spec (algebraMap K (PresentedChart i A.J)) := by
  rw [framedQuot_ι_base]
  exact (presentedConditions A.J).cutPatch_base i

end HilbertQuarter.QuotScheme
