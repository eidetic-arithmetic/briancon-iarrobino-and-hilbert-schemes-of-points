import RelativeQuotOverlapGluing
import QuotPrincipalTransition

/-! # The normalized cut cover of a full framed Quot overlap -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HilbertQuarter.QuotScheme.FramedModel

open AffineTest Overlap PolyModule

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 2048

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (U V : FramedModel (q := q) N r e)

private abbrev CommonPrincipalOverlap := {c : Pol K U.a × Pol K V.a //
  U.toAmbientModel.principal c.1 = V.toAmbientModel.principal c.2}

private abbrev principalOpens (n : ℕ) (c : CommonPrincipalOverlap U V) :=
  principalSupportOpen (e := e) (n := n) U.J c.val.1

private theorem principalOpens_iSup (n : ℕ) :
    (⨆ c, principalOpens U V n c) = U.toAmbientModel.overlap V.toAmbientModel :=
  U.toAmbientModel.commonOpens_eq_overlap V.toAmbientModel

/-- The full overlap is covered by the simultaneous common principal opens
refined by both normalized word bases. -/
def principalTransitionOverlapCover (n : ℕ) :
    (U.toAmbientModel.overlap (e := e) (n := n) V.toAmbientModel).toScheme.OpenCover.{0} := by
  let C (c : CommonPrincipalOverlap U V) : (principalOpens U V n c).toScheme.OpenCover.{0} :=
    principalTransitionCover (U.overlapRingEquiv V c.property) (U.overlapMatrix V c.property)
  let ι (c : CommonPrincipalOverlap U V) :=
    (U.toAmbientModel.scheme (e := e) (n := n)).homOfLE
      (U.principalSupportOpen_le_overlap V n c.property)
  let I := Σ c : CommonPrincipalOverlap U V, (C c).I₀
  let g (i : I) := (C i.1).f i.2 ≫ ι i.1
  have hg (i : I) : IsOpenImmersion (g i) := by
    let _ : IsOpenImmersion ((C i.1).f i.2) := (C i.1).map_prop i.2
    exact inferInstanceAs (IsOpenImmersion ((C i.1).f i.2 ≫ ι i.1))
  refine ⟨⟨I, fun i => (C i.1).X i.2, g⟩, ?_⟩
  rw [Scheme.presieve₀_mem_precoverage_iff]
  refine ⟨fun x => ?_, hg⟩
  have hx : x.val ∈ ⨆ c, principalOpens U V n c := (principalOpens_iSup U V n).symm ▸ x.property
  obtain ⟨c, hc⟩ := Opens.mem_iSup.mp hx
  let y : (principalOpens U V n c).toScheme := ⟨x.val, hc⟩
  obtain ⟨w, hw⟩ := (C c).covers y
  exact ⟨⟨c, (C c).idx y⟩, w, by
    change ι c ((C c).f ((C c).idx y) w) = x
    rw [hw]
    exact Subtype.ext (Scheme.homOfLE_apply (U.principalSupportOpen_le_overlap V n c.property) y)⟩

/-- The actual cover map is the principal realization of the universal
point of the normalized transition cut, included into the full overlap. -/
theorem principalTransitionOverlapCover_f {n : ℕ} {g : Pol K U.a} {h : Pol K V.a}
    (H : U.toAmbientModel.principal g = V.toAmbientModel.principal h)
    (i : Index U.a e n) (j : Index V.a e n) :
    (U.principalTransitionOverlapCover V n).f ⟨⟨(g, h), H⟩, ⟨i, j⟩⟩ =
      principalSupportRealize U.J g i
        (principalTransitionUniversalPoint i j (U.overlapRingEquiv V H) (U.overlapMatrix V H)).val ≫
          (U.toAmbientModel.scheme (e := e) (n := n)).homOfLE
            (U.principalSupportOpen_le_overlap V n H) :=
  rfl

end HilbertQuarter.QuotScheme.FramedModel
