import QuotGrassmannian

/-! # Finite chart coverage and finite type for the actual Grassmannian -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
namespace HilbertQuarter.QuotScheme
open AffineTest ChartRing Coverage Jets MatrixChart Monomial Overlap PolyModule

set_option backward.isDefEq.respectTransparency false

private theorem index_eq_of_map_basis_eq {m b r : ℕ} (i j : Index m b r)
    (h : i.L.basis.map Subtype.val = j.L.basis.map Subtype.val) : i = j := by
  have hs : i.L.step = j.L.step := i.h.ordinary.trans j.h.ordinary.symm
  have hp : i.L.std = j.L.std := by
    funext x
    apply propext
    have hmem (k : Index m b r) : x ∈ k.L.basis.map Subtype.val ↔ k.L.std x := by
      constructor
      · intro hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.property
      · intro hx
        exact List.mem_map.mpr ⟨⟨x, hx⟩, k.h.all _, rfl⟩
    rw [← hmem i, ← hmem j, h]
  cases i with
  | mk L hL =>
    cases j with
    | mk M hM =>
      cases L with
      | mk step₁ std₁ basis₁ =>
        cases M with
        | mk step₂ std₂ basis₂ =>
          change step₁ = step₂ at hs
          change std₁ = std₂ at hp
          cases hs
          cases hp
          have hb : basis₁ = basis₂ :=
            (List.map_injective_iff.mpr Subtype.val_injective) h
          cases hb
          rfl

private def shortCode {b r : ℕ} (i : {i : Index 0 b r // Short i.L r}) :
    Fin r → Fin r × Fin b := fun k =>
  let t := i.val.L.basis[k.val]'(i.val.h.size.symm ▸ k.isLt)
  (⟨deg t.val.1, i.property t⟩, t.val.2)

private theorem monZero_deg_injective : Function.Injective (deg (m := 0)) := by
  intro x y h
  cases x with
  | last a =>
    cases y with
    | last b =>
      change a = b at h
      rw [h]

private theorem shortCode_injective (b r : ℕ) :
    Function.Injective (shortCode (b := b) (r := r)) := by
  intro i j h
  apply Subtype.ext
  apply index_eq_of_map_basis_eq
  apply List.ext_getElem
  · simp only [List.length_map, i.val.h.size, j.val.h.size]
  · intro k hi hj
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    let t : Fin r := ⟨k, by simpa only [i.val.h.size] using hi⟩
    have hv := congrFun h t
    apply Prod.ext
    · apply monZero_deg_injective
      exact congrArg (fun s : Fin r × Fin b => s.1.val) hv
    · exact congrArg (fun s : Fin r × Fin b => s.2) hv

private theorem spec_kernel_eq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    RingHom.ker (hom A (affine B) (spec f)) = RingHom.ker f := by
  rw [hom_spec, RingHom.ker_comp_of_injective]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).injective

private theorem field_point_has_short_chart {K F : Type} [Field K] [Field F] [Algebra K F]
    {m b r : ℕ} (p : Points K false F m b r) :
    ∃ (i : Index m b r) (g : R i K false →ₐ[K] F), Short i.L r ∧
        realize K false i g = p.val := by
  let W := fieldPoint K false F p
  obtain ⟨L, hL, hshort, g, hg⟩ := (covered_iff W.val K).mp W.property
  let i : Index m b r := ⟨L, hL⟩
  obtain ⟨j, f, hp⟩ := factor K false F p
  refine ⟨i, g, hshort, ?_⟩
  rw [← hp, realize_eq]
  change obj i g = W.val at hg
  exact hg.trans (fieldPoint_eq K false F p j f hp)

private theorem cut_ideal_of_realize_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {m b r : ℕ} (D : ClosedConditions K m b r) (i j : Index m b r)
    (g : R i K false →ₐ[K] F) (f : R j K false →ₐ[K] F)
    (h : realize K false i g = realize K false j f)
    (hf : D.ideal j ≤ RingHom.ker f.toRingHom) : D.ideal i ≤ RingHom.ker g.toRingHom := by
  have hdata : data K false i (spec g.toRingHom) = data K false j (spec f.toRingHom) :=
    (equal_iff K false i j _ _).mp h
  have hagree := D.agrees (spec g.toRingHom) (spec f.toRingHom) hdata
  simp only [spec_kernel_eq] at hagree
  exact hagree.mpr hf

private theorem cut_realize_lift_forget {K F : Type} [Field K] [Field F] [Algebra K F]
    {m b r : ℕ} (D : ClosedConditions K m b r) (i : Index m b r)
    (g : R i K false →ₐ[K] F) (hker : D.ideal i ≤ RingHom.ker g.toRingHom) :
    (D.forgetPoint (D.cutRealize i (Ideal.Quotient.liftₐ (D.ideal i) g
      (fun _ hz => hker hz)))).val = realize K false i g := by
  let g' : D.A i →ₐ[K] F := Ideal.Quotient.liftₐ (D.ideal i) g (fun _ hz => hker hz)
  change (spec g'.toRingHom ≫ D.cutPatch i) ≫ D.cutForget = realize K false i g
  rw [Category.assoc, D.cutPatch_forget, ← Category.assoc]
  unfold ClosedConditions.includeCut realize spec
  rw [← Spec.map_comp]
  rfl

private theorem cut_has_short_chart {K F : Type} [Field K] [Field F] [Algebra K F]
    {m b r : ℕ} (D : ClosedConditions K m b r) (p : FieldPointDimension.Points D.cutBase F) :
    ∃ (i : Index m b r) (f : D.A i →ₐ[K] F), Short i.L r ∧ D.cutRealize i f = p := by
  obtain ⟨i, g, hshort, hg⟩ := field_point_has_short_chart (D.forgetPoint p)
  obtain ⟨j, f, hf, hp⟩ := D.cut_points_condition p
  have hker := cut_ideal_of_realize_eq D i j g f (hg.trans hp.symm) hf
  let g' : D.A i →ₐ[K] F := Ideal.Quotient.liftₐ (D.ideal i) g (fun _ hz => hker hz)
  refine ⟨i, g', hshort, (D.cutFieldEquiv (F := F)).injective ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (cut_realize_lift_forget D i g hker).trans hg

private def shortChartCover {K : Type} [Field K] {b r : ℕ} (D : ClosedConditions K 0 b r) :
    D.cutScheme.OpenCover.{0} where
  I₀ := {i : Index 0 b r // Short i.L r}
  X i := D.cut i.val
  f i := D.cutPatch i.val
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    let F := D.cutScheme.residueField x
    let p := D.cutScheme.fromSpecResidueField x
    let c := Spec.preimage (p ≫ D.cutBase)
    let : Algebra K F := c.hom.toAlgebra
    let pt : FieldPointDimension.Points D.cutBase F :=
      ⟨p, (Spec.map_preimage (p ≫ D.cutBase)).symm⟩
    obtain ⟨i, g, hi, hg⟩ := cut_has_short_chart D pt
    refine ⟨⟨i, hi⟩, ⟨(spec g.toRingHom) (default : affine F), ?_⟩⟩
    change (spec g.toRingHom ≫ D.cutPatch i) (default : affine F) = x
    have h : spec g.toRingHom ≫ D.cutPatch i = p := congrArg Subtype.val hg
    rw [h]
    exact D.cutScheme.fromSpecResidueField_apply x _

/-- The Grassmannian is covered by finitely many short normalized charts. -/
theorem grassmannianBase_quasiCompact (K : Type) [Field K] (b r : ℕ) :
    QuasiCompact (grassmannianBase K b r) := by
  let D := presentedConditions (e := b) (n := r) (grassmannianIdeal K)
  let U := shortChartCover D
  let : Finite U.I₀ := Finite.of_injective shortCode (shortCode_injective b r)
  let : ∀ i : U.I₀, CompactSpace (U.X i : Scheme) := fun i =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (D.A i.val)) : Scheme))
  let : CompactSpace (grassmannianScheme K b r : Scheme) := U.compactSpace
  exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)
    (f := grassmannianBase K b r)).mpr inferInstance

/-- Every normalized chart is of finite type over the ground field. -/
theorem grassmannianBase_locallyOfFiniteType (K : Type) [Field K] (b r : ℕ) :
    LocallyOfFiniteType (grassmannianBase K b r) := by
  let D := presentedConditions (e := b) (n := r) (grassmannianIdeal K)
  change LocallyOfFiniteType D.cutBase
  apply IsZariskiLocalAtSource.of_openCover D.cutAtlas.glue.openCover
  intro i
  change LocallyOfFiniteType (D.cutPatch i ≫ D.cutBase)
  rw [D.cutPatch_base]
  exact HasRingHomProperty.Spec_iff.mpr (D.cutPresentation.finiteType i)

end HilbertQuarter.QuotScheme
