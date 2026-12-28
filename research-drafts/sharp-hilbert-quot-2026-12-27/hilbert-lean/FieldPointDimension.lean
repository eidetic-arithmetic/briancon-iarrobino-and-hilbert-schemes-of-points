import GlueAtlas
import AffineTest
import PointRank
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

open AlgebraicGeometry CategoryTheory
open scoped Cardinal

namespace HilbertQuarter.FieldPointDimension

open AffineTest

variable {K : Type} [Field K]

/-- An affine open cover by finitely generated algebras over the base field. -/
structure AffinePresentation {X : Scheme.{0}} (f : X ⟶ affine K) where
  I : Type
  ring : I → CommRingCat.{0}
  scalar : ∀ i, K →+* ring i
  finiteType : ∀ i, (scalar i).FiniteType
  map : ∀ i, Spec (ring i) ⟶ X
  isOpen : ∀ i, IsOpenImmersion (map i)
  over : ∀ i, map i ≫ f = spec (scalar i)
  cover : ∀ x : X, ∃ (i : I) (y : Spec (ring i)), map i y = x

/-- Points with values in a field extension, over the given base. -/
def Points {X : Scheme.{0}} (f : X ⟶ affine K) (F : Type) [Field F] [Algebra K F] :=
  { p : affine F ⟶ X // p ≫ f = spec (algebraMap K F) }

/-- Extend the field of definition of a point. -/
noncomputable def changeField {X : Scheme.{0}} {f : X ⟶ affine K}
    {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]
    (j : E →ₐ[K] F) (q : Points f E) : Points f F :=
  ⟨spec j.toRingHom ≫ q.val, by
    rw [Category.assoc, q.property, spec, spec, ← Spec.map_comp]
    congr 1
    ext x
    exact j.commutes x⟩

/-- A point may be extended to a larger field before checking that it descends.
The extension may in particular be an algebraic closure to split its support. -/
def DescendsAfterExtension {X : Scheme.{0}} (f : X ⟶ affine K) (b : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] (p : Points f F),
    ∃ (G : Type) (_ : Field G) (_ : Algebra K G) (i : F →ₐ[K] G)
      (E : Type) (_ : Field E) (_ : Algebra K E) (j : E →ₐ[K] G) (q : Points f E),
      Algebra.trdeg K E ≤ (b : Cardinal) ∧ changeField j q = changeField i p

private theorem trdeg_range_field_comp {A F G : Type} [CommRing A] [Field F] [Field G]
    [Algebra K A] [Algebra K F] [Algebra K G] (i : F →ₐ[K] G) (g : A →ₐ[K] F) :
    Algebra.trdeg K (i.comp g).range = Algebra.trdeg K g.range := by
  have hr : (i.comp g.range.val).range = (i.comp g).range :=
    (AffineRank.range_comp _ g.rangeRestrict_surjective (i.comp g.range.val)).symm
  rw [← hr]
  let j := (i.comp g.range.val).rangeRestrict
  have hsurj : Function.Surjective j := (i.comp g.range.val).rangeRestrict_surjective
  have hinj : Function.Injective j := fun _ _ h =>
    Subtype.ext (i.injective (congrArg Subtype.val h))
  exact (trdeg_le_of_surjective j hsurj).antisymm (trdeg_le_of_injective j hinj)

namespace AffinePresentation

variable {X : Scheme.{0}} {f : X ⟶ affine K} (D : AffinePresentation f)

noncomputable abbrev chartAlgebra (i : D.I) : Algebra K (D.ring i) := (D.scalar i).toAlgebra

theorem chart_finiteType (i : D.I) :
    letI := D.chartAlgebra i
    Algebra.FiniteType K (D.ring i) :=
  D.finiteType i

/-- Realize an affine coordinate point in the scheme. -/
noncomputable def realize (i : D.I) {F : Type} [Field F] [Algebra K F]
    (g : letI := D.chartAlgebra i; D.ring i →ₐ[K] F) : Points f F := by
  let : Algebra K (D.ring i) := D.chartAlgebra i
  refine ⟨spec g.toRingHom ≫ D.map i, ?_⟩
  rw [Category.assoc,D.over, spec, spec, ← Spec.map_comp]
  congr 1
  ext x
  exact g.commutes x

/-- A field point whose image lies in a patch has affine coordinates in that patch. -/
theorem factor_in (i : D.I) {F : Type} [Field F] [Algebra K F] (p : Points f F)
    (hp : p.val (default : affine F) ∈ Set.range (D.map i)) :
    ∃ g : letI := D.chartAlgebra i; D.ring i →ₐ[K] F, D.realize i g = p := by
  let : Algebra K (D.ring i) := D.chartAlgebra i
  let : IsOpenImmersion (D.map i) := D.isOpen i
  have h : Set.range p.val ⊆ Set.range (D.map i) := by
    rintro _ ⟨t,rfl⟩
    have ht : t = (default : affine F) := Subsingleton.elim _ _
    rw [ht]
    exact hp
  let g := IsOpenImmersion.lift (D.map i) p.val h
  have hg : g ≫ D.map i = p.val := IsOpenImmersion.lift_fac _ _ h
  have hgK : g ≫ Spec.algebraMap K (D.ring i) = Spec.algebraMap K F := by
    change g ≫ spec (D.scalar i) = spec (algebraMap K F)
    rw [← D.over, ← Category.assoc, hg, p.property]
  obtain ⟨a,ha⟩ := (Spec.homEquivAlgHom (R := K) (A := D.ring i) (B := F)).symm.surjective
    ⟨g,hgK⟩
  exact ⟨a, Subtype.ext ((congrArg (fun x => x.val ≫ D.map i) ha).trans hg)⟩

theorem factor {F : Type} [Field F] [Algebra K F] (p : Points f F) :
    ∃ (i : D.I) (g : letI := D.chartAlgebra i; D.ring i →ₐ[K] F), D.realize i g = p := by
  obtain ⟨i,y,hy⟩ := D.cover (p.val (default : affine F))
  obtain ⟨g,hg⟩ := D.factor_in i p ⟨y,hy⟩
  exact ⟨i,g,hg⟩

theorem realize_injective (i : D.I) {F : Type} [Field F] [Algebra K F] :
    Function.Injective (D.realize i (F := F)) := by
  let : Algebra K (D.ring i) := D.chartAlgebra i
  let : IsOpenImmersion (D.map i) := D.isOpen i
  intro a b h
  have h' : spec a.toRingHom ≫ D.map i = spec b.toRingHom ≫ D.map i := congrArg Subtype.val h
  have h'' := (cancel_mono (D.map i)).mp h'
  exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h''))

theorem changeField_realize (i : D.I) {E F : Type} [Field E] [Field F]
    [Algebra K E] [Algebra K F] (j : E →ₐ[K] F)
    (g : letI := D.chartAlgebra i; D.ring i →ₐ[K] E) :
    letI := D.chartAlgebra i
    changeField j (D.realize i g) = D.realize i (j.comp g) := by
  let : Algebra K (D.ring i) := D.chartAlgebra i
  apply Subtype.ext
  change spec j.toRingHom ≫ spec g.toRingHom ≫ D.map i = spec (j.comp g).toRingHom ≫ D.map i
  rw [← Category.assoc]
  congr 1
  exact (Spec.map_comp _ _).symm

theorem dim_eq :
    topologicalKrullDim X = ⨆ i, ringKrullDim (D.ring i) := by
  have he (i : D.I) : topologicalKrullDim (Spec (D.ring i)) = ringKrullDim (D.ring i) :=
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  apply le_antisymm
  · rw [OpenAtlas.dim_points]
    refine iSup_le fun x => ?_
    obtain ⟨i,y,rfl⟩ := D.cover x
    refine le_iSup_of_le i ?_
    let : IsOpenImmersion (D.map i) := D.isOpen i
    rw [← he, OpenAtlas.dim_points, coheight_eq_of_isOpenImmersion]
    exact le_iSup (fun z : Spec (D.ring i) => (Order.coheight z : WithBot ℕ∞)) y
  · refine iSup_le fun i => ?_
    let : IsOpenImmersion (D.map i) := D.isOpen i
    exact (he i).ge.trans (D.map i).isOpenEmbedding.isInducing.topologicalKrullDim_le

include D in
set_option maxHeartbeats 1000000 in
/-- Dimension is equivalent to descent of every field point to a field of bounded
transcendence degree, allowing the point to be extended before it descends. -/
theorem dim_le_iff_descendsAfterExtension (b : ℕ) :
    topologicalKrullDim X ≤ (b : WithBot ℕ∞) ↔ DescendsAfterExtension f b := by
  rw [D.dim_eq, iSup_le_iff]
  constructor
  · intro hb F _ _ p
    obtain ⟨i,g,rfl⟩ := D.factor p
    let : Algebra K (D.ring i) := D.chartAlgebra i
    let : Algebra.FiniteType K (D.ring i) := D.chart_finiteType i
    let E := FractionRing g.range
    let j : E →ₐ[K] F := IsFractionRing.liftAlgHom (g := g.range.val) Subtype.val_injective
    let gE : D.ring i →ₐ[K] E := (IsScalarTower.toAlgHom K g.range E).comp g.rangeRestrict
    have hj : j.comp gE = g := by
      ext x
      change IsFractionRing.lift (g := g.range.val.toRingHom) Subtype.val_injective (algebraMap g.range E (g.rangeRestrict x)) = _
      exact IsFractionRing.lift_algebraMap
        (g := g.range.val.toRingHom) (fun _ _ h => Subtype.ext h) (g.rangeRestrict x)
    have ht : Algebra.trdeg K g.range ≤ (b : Cardinal) := by
      by_contra! h
      have hfin : Algebra.trdeg K g.range < Cardinal.aleph0 := by
        let : Algebra.FiniteType K g.range := Algebra.FiniteType.of_surjective
          g.rangeRestrict g.rangeRestrict_surjective
        exact trdeg_lt_aleph0_of_finiteType
      let d := (Algebra.trdeg K g.range).toNat
      have hd : (d : Cardinal) = Algebra.trdeg K g.range := Cardinal.cast_toNat_of_lt_aleph0 hfin
      have hbd := AffineRank.le_of_point g hd.le
      exact (not_le_of_gt h) (hd ▸ (Nat.cast_le (α := Cardinal)).mpr
        (Nat.cast_le.mp (hbd.trans (hb i))))
    have hE : Algebra.trdeg K E = Algebra.trdeg K g.range := by
      let : Algebra.IsAlgebraic g.range E := IsLocalization.isAlgebraic E (nonZeroDivisors g.range)
      rw [← trdeg_add_eq K g.range (A := E), trdeg_eq_zero (R := g.range), add_zero]
    refine ⟨F,inferInstance,inferInstance,AlgHom.id K F,
      E,inferInstance,inferInstance,j,D.realize i gE,hE.trans_le ht,?_⟩
    rw [D.changeField_realize, hj, D.changeField_realize, AlgHom.id_comp]
  · intro hb i
    let : Algebra K (D.ring i) := D.chartAlgebra i
    let : Algebra.FiniteType K (D.ring i) := D.chart_finiteType i
    rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun chain => ?_
    obtain ⟨F,_,_,g,hg⟩ := AffineRank.point_of_le K (Order.LTSeries.length_le_krullDim chain)
    obtain ⟨G,_,_,a,E,_,_,j,q,hE,hq⟩ := hb F (D.realize i g)
    rw [D.changeField_realize] at hq
    have hg' : (chain.length : Cardinal) ≤ Algebra.trdeg K (a.comp g).range := by
      rwa [trdeg_range_field_comp]
    have hr : q.val (default : affine E) ∈ Set.range (D.map i) := by
      have he := congrArg (fun (p : Points f G) => p.val (default : affine G)) hq
      change q.val (spec j.toRingHom (default : affine G)) =
        D.map i (spec (a.comp g).toRingHom (default : affine G)) at he
      have hpoint : spec j.toRingHom (default : affine G) = (default : affine E) :=
        Subsingleton.elim _ _
      rw [hpoint] at he
      exact ⟨_,he.symm⟩
    obtain ⟨gE,hgE⟩ := D.factor_in i q hr
    rw [← hgE, D.changeField_realize] at hq
    have hcomp := D.realize_injective i hq
    rw [← hcomp] at hg'
    have hrange : Algebra.trdeg K (j.comp gE).range ≤ Algebra.trdeg K E := by
      rw [trdeg_range_field_comp]
      exact trdeg_le_of_injective gE.range.val Subtype.val_injective
    exact (Nat.cast_le (α := WithBot ℕ∞)).mpr ((Nat.cast_le (α := Cardinal)).mp
      (hg'.trans (hrange.trans hE)))

end AffinePresentation

/-- The canonical presentation of a locally finite-type scheme by its affine opens. -/
noncomputable def ofLocallyOfFiniteType {X : Scheme.{0}} (f : X ⟶ affine K)
    [LocallyOfFiniteType f] : AffinePresentation f where
  I := X.affineOpens
  ring U := Γ(X,U.val)
  scalar U := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U.val (by simp)).hom
  finiteType U := by
    have h := f.finiteType_appLE (isAffineOpen_top (affine K)) U.property (by simp)
    exact h.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective)
  map U := U.property.fromSpec
  isOpen U := U.property.isOpenImmersion_fromSpec
  over U := by
    change _ = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U.val (by simp))
    rw [Spec.map_comp]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (affine K))
      U.property (by simp), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  cover x := by
    obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by trivial)
    refine ⟨⟨U,hU⟩, hU.primeIdealOf ⟨x,hx⟩, ?_⟩
    exact hU.fromSpec_primeIdealOf ⟨x,hx⟩

/-- A field-natural equivalence transfers every finite upper dimension bound between
actual locally finite-type schemes over the ground field. -/
theorem dim_le_iff_of_fieldEquiv {X Y : Scheme.{0}} (f : X ⟶ affine K) (g : Y ⟶ affine K)
    [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (E : ∀ (F : Type) [Field F] [Algebra K F], Points f F ≃ Points g F)
    (natural : ∀ (L F : Type) [Field L] [Field F] [Algebra K L] [Algebra K F]
      (j : L →ₐ[K] F) (q : Points f L), E F (changeField j q) = changeField j (E L q))
    (b : ℕ) :
    topologicalKrullDim X ≤ (b : WithBot ℕ∞) ↔ topologicalKrullDim Y ≤ (b : WithBot ℕ∞) := by
  rw [(ofLocallyOfFiniteType f).dim_le_iff_descendsAfterExtension,
    (ofLocallyOfFiniteType g).dim_le_iff_descendsAfterExtension]
  constructor
  · intro hf F _ _ p
    obtain ⟨G,_,_,i,L,_,_,j,q,hL,hq⟩ := hf F ((E F).symm p)
    refine ⟨G,inferInstance,inferInstance,i,L,inferInstance,inferInstance,j,E L q,hL,?_⟩
    rw [← natural, hq, natural, Equiv.apply_symm_apply]
  · intro hg F _ _ p
    obtain ⟨G,_,_,i,L,_,_,j,q,hL,hq⟩ := hg F (E F p)
    refine ⟨G,inferInstance,inferInstance,i,L,inferInstance,inferInstance,j,(E L).symm q,hL,
      (E G).injective ?_⟩
    rw [natural, natural, Equiv.apply_symm_apply, hq]

end HilbertQuarter.FieldPointDimension
