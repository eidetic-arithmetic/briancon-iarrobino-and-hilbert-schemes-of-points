import RelativeQuotTripleGluing
import QuotPrincipalUnitOpen

/-! # The scheme gluing datum of the actual framed whole-support overlaps -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter.QuotScheme
open AffineTest PolyModule

set_option maxHeartbeats 700000
set_option maxRecDepth 2048

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ affine K}
    {r e : ℕ} {N : X.Modules} (A B C : FramedModel (q := q) N r e) (n : ℕ)

local notation:max "Q[" A "]" => AmbientModel.scheme (e := e) (n := n) (FramedModel.toAmbientModel A)
local notation:max "U[" A "," B "]" => AmbientModel.overlap (e := e) (n := n)
  (FramedModel.toAmbientModel A) (FramedModel.toAmbientModel B)
local notation:max "T[" A "," B "," C "]" => FramedModel.tripleOverlap A B C n

private theorem selfOverlap_top : U[A,A] = ⊤ := by
  apply top_unique
  rw [← principalSupportOpen_one A.J]
  exact A.principalSupportOpen_le_overlap A n (g := 1) (h := 1) rfl

private theorem selfOverlap_ι_iso : IsIso U[A,A].ι := by
  let E := (Q[A]).isoOfEq (selfOverlap_top A n) ≪≫ (Q[A]).topIso
  have hE : E.hom = U[A,A].ι := by
    change ((Q[A]).isoOfEq (selfOverlap_top A n)).hom ≫ (Q[A]).topIso.hom = _
    exact Scheme.isoOfEq_hom_ι _ _
  exact hE ▸ inferInstanceAs (IsIso E.hom)

private theorem principalSelf_hom_id : (A.principalQuotIso A (g := (1 : Pol K A.a))
    (h := 1) rfl n).hom = 𝟙 _ := by
  let E := A.principalQuotIso A (g := (1 : Pol K A.a)) (h := 1) rfl n
  have hE : E.hom ≫ E.hom = E.hom :=
    A.principalQuotIso_trans_actual A A (g := 1) (h := 1) (k := 1) rfl rfl n
  exact (cancel_mono E.hom).mp (hE.trans (Category.id_comp _).symm)

private theorem selfOverlap_hom_id : (A.overlapIso A n).hom = 𝟙 _ := by
  have hu : principalSupportOpen (e := e) (n := n) A.J 1 = U[A,A] :=
    (principalSupportOpen_one A.J).trans (selfOverlap_top A n).symm
  let i := (Q[A]).homOfLE (A.principalSupportOpen_le_overlap A n (g := 1) (h := 1) rfl)
  let _ : IsIso i := inferInstanceAs (IsIso ((Q[A]).isoOfEq hu).hom)
  apply (cancel_epi i).mp
  have h := A.overlapIso_hom_principal A n (g := 1) (h := 1) rfl
  change i ≫ (A.overlapIso A n).hom = (A.principalQuotIso A (g := 1) (h := 1) rfl n).hom ≫ i at h
  rw [principalSelf_hom_id,Category.id_comp] at h
  exact h.trans (Category.comp_id _).symm

private abbrev tripleFirst : T[A,B,C].toScheme ⟶ U[A,B] := (Q[A]).homOfLE inf_le_left
private abbrev tripleSecond : T[A,B,C].toScheme ⟶ U[A,C] := (Q[A]).homOfLE inf_le_right

private def rotateTriple : T[A,B,C].toScheme ⟶ T[B,C,A].toScheme :=
  A.tripleOverlapMap B C n ≫ ((Q[B]).isoOfEq (inf_comm _ _ : T[B,A,C] = T[B,C,A])).hom

@[reassoc]
private theorem rotateTriple_base : rotateTriple A B C n ≫ T[B,C,A].ι =
    tripleFirst A B C n ≫ (A.overlapIso B n).hom ≫ U[B,A].ι := by
  simp only [rotateTriple,Category.assoc,Scheme.isoOfEq_hom_ι,FramedModel.tripleOverlapMap_ι]

@[reassoc]
private theorem rotateTriple_snd : rotateTriple A B C n ≫ tripleSecond B C A n =
    tripleFirst A B C n ≫ (A.overlapIso B n).hom := by
  apply (cancel_mono U[B,A].ι).mp
  simpa only [Category.assoc,Scheme.homOfLE_ι] using rotateTriple_base A B C n

@[reassoc]
private theorem rotateTriple_comp : rotateTriple A B C n ≫ tripleFirst B C A n ≫ (B.overlapIso C n).hom ≫ U[C,B].ι =
    tripleSecond A B C n ≫ (A.overlapIso C n).hom ≫ U[C,A].ι := by
  simp only [rotateTriple,Scheme.isoOfEq_hom,Category.assoc,Scheme.homOfLE_homOfLE_assoc]
  exact A.overlapIso_trans_on_triple B C n

private theorem overlap_hom_inverse : (A.overlapIso B n).hom ≫ (B.overlapIso A n).hom = 𝟙 _ := by
  have hu : T[A,B,A] = U[A,B] := inf_eq_left.mpr ((selfOverlap_top A n).symm ▸ le_top)
  let j := tripleFirst A B A n
  let _ : IsIso j := inferInstanceAs (IsIso ((Q[A]).isoOfEq hu).hom)
  apply (cancel_epi j).mp
  apply (cancel_mono U[A,B].ι).mp
  calc
    _ = (rotateTriple A B A n ≫ tripleSecond B A A n ≫ (B.overlapIso A n).hom) ≫ U[A,B].ι := by
      simp only [Category.assoc,rotateTriple_snd_assoc,j]
    _ = tripleSecond A B A n ≫ (A.overlapIso A n).hom ≫ U[A,A].ι := by
      change (rotateTriple A B A n ≫ tripleFirst B A A n ≫ (B.overlapIso A n).hom) ≫ U[A,B].ι = _
      simpa only [Category.assoc] using rotateTriple_comp A B A n
    _ = _ := by simp only [selfOverlap_hom_id,Category.id_comp,Category.comp_id,j,Scheme.homOfLE_ι]

private theorem rotateTriple_cocycle :
    rotateTriple A B C n ≫ rotateTriple B C A n ≫ rotateTriple C A B n = 𝟙 _ := by
  apply (cancel_mono T[A,B,C].ι).mp
  simp only [Category.assoc,Category.id_comp,rotateTriple_base,rotateTriple_comp,rotateTriple_snd_assoc]
  rw [← Category.assoc ((A.overlapIso B n).hom),overlap_hom_inverse,Category.id_comp,Scheme.homOfLE_ι]

private abbrev triplePullbackIso : T[A,B,C].toScheme ≅ pullback U[A,B].ι U[A,C].ι :=
  (isPullback_opens_inf U[A,B] U[A,C]).isoPullback

private def pullbackTransition : pullback U[A,B].ι U[A,C].ι ⟶ pullback U[B,C].ι U[B,A].ι :=
  (triplePullbackIso A B C n).inv ≫ rotateTriple A B C n ≫ (triplePullbackIso B C A n).hom

private theorem pullbackTransition_snd : pullbackTransition A B C n ≫ pullback.snd _ _ =
    pullback.fst _ _ ≫ (A.overlapIso B n).hom := by
  have hF : (triplePullbackIso A B C n).inv ≫ tripleFirst A B C n = pullback.fst _ _ :=
    (isPullback_opens_inf U[A,B] U[A,C]).isoPullback_inv_fst
  have hS : (triplePullbackIso B C A n).hom ≫ pullback.snd _ _ = tripleSecond B C A n :=
    (isPullback_opens_inf U[B,C] U[B,A]).isoPullback_hom_snd
  rw [pullbackTransition,Category.assoc,Category.assoc,hS,rotateTriple_snd,
    ← Category.assoc ((triplePullbackIso A B C n).inv),hF]

private theorem pullbackTransition_cocycle :
    pullbackTransition A B C n ≫ pullbackTransition B C A n ≫ pullbackTransition C A B n = 𝟙 _ := by
  simp only [pullbackTransition,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc (rotateTriple B C A n),← Category.assoc (rotateTriple A B C n),
    rotateTriple_cocycle,Category.id_comp,Iso.inv_hom_id]

/-- Glue all of the framed whole-support models using their actual overlap
isomorphisms and the cocycle on the full triple overlap. -/
def framedQuotGlueData : Scheme.GlueData.{0} where
  J := FramedModel (q := q) N r e
  U A := Q[A]
  V p := U[p.1,p.2]
  f A B := U[A,B].ι
  f_id A := selfOverlap_ι_iso A n
  t A B := (A.overlapIso B n).hom
  t_id A := selfOverlap_hom_id A n
  t' A B C := pullbackTransition A B C n
  t_fac A B C := pullbackTransition_snd A B C n
  cocycle A B C := pullbackTransition_cocycle A B C n
  f_open A B := inferInstance

end HilbertQuarter.QuotScheme
