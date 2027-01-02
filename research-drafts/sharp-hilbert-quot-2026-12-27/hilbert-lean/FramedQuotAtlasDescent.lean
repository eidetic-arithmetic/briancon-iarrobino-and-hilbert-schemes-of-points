import Mathlib.AlgebraicGeometry.GluingOneHypercover

/-! # Assembling local classifications on a prescribed glued atlas -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HilbertQuarter.QuotScheme

universe v

set_option backward.isDefEq.respectTransparency false

variable (D : Scheme.GlueData.{0}) (F : Sheaf Scheme.zariskiTopology.{0} (Type v))
  (s : ∀ i : D.J, F.obj.obj (op (D.U i)))

/-- Maps into two charts have the same image in the atlas exactly when they
classify the same section. It suffices to check this on affine test schemes. -/
def AtlasOverlapComparison : Prop :=
  ∀ (R : CommRingCat.{0}) (i j : D.J) (a : Spec R ⟶ D.U i) (b : Spec R ⟶ D.U j),
    F.obj.map a.op (s i) = F.obj.map b.op (s j) ↔ a ≫ D.ι i = b ≫ D.ι j

/-- Agreement of chart classifications can be checked by factoring the
two maps through the prescribed overlap. -/
theorem atlasOverlapComparison_of_factorization
    (h : ∀ (R : CommRingCat.{0}) (i j : D.J) (a : Spec R ⟶ D.U i) (b : Spec R ⟶ D.U j),
      F.obj.map a.op (s i) = F.obj.map b.op (s j) ↔
        ∃ u : Spec R ⟶ D.V (i, j), u ≫ D.f i j = a ∧ u ≫ D.t i j ≫ D.f j i = b) :
    AtlasOverlapComparison D F s := by
  intro R i j a b
  rw [h]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    simp only [Category.assoc, D.glue_condition]
  · intro e
    obtain ⟨u, hu, hv⟩ := PullbackCone.IsLimit.lift' (D.vPullbackConeIsLimit i j) a b e
    exact ⟨u, hu, hv⟩

/-- Each section is locally classified by charts. -/
def AtlasLocalClassification : Prop :=
  ∀ (T : Scheme.{0}) (y : F.obj.obj (op T)), ∃ U : T.OpenCover.{0},
    ∀ k : U.I₀, ∃ (i : D.J) (a : U.X k ⟶ D.U i),
      F.obj.map a.op (s i) = F.obj.map (U.f k).op y

private theorem section_ext_cover {T : Scheme.{0}} (U : T.OpenCover.{0})
    {x y : F.obj.obj (op T)}
    (h : ∀ k : U.I₀, F.obj.map (U.f k).op x = F.obj.map (U.f k).op y) : x = y := by
  apply (F.property.isSheafFor _ U.mem_grothendieckTopology).isSeparatedFor.ext
  rintro V f ⟨_, v, _, ⟨k⟩, rfl⟩
  simpa only [op_comp, Functor.map_comp, types_comp_apply] using congrArg (F.obj.map v.op) (h k)

private theorem sections_on_composite {S T U : Scheme.{0}} (a : S ⟶ T) (b : T ⟶ U)
    (z : F.obj.obj (op U)) :
    F.obj.map (a ≫ b).op z = F.obj.map a.op (F.obj.map b.op z) := by
  simp only [op_comp, Functor.map_comp, types_comp_apply]

/-- To cover every section by chart classifications, it suffices to cover
the sections over affine tests. -/
theorem atlasLocalClassification_of_affine
    (hc : ∀ (R : CommRingCat.{0}) (y : F.obj.obj (op (Spec R))),
      ∃ U : (Spec R).OpenCover.{0}, ∀ k : U.I₀, ∃ (i : D.J) (a : U.X k ⟶ D.U i),
        F.obj.map a.op (s i) = F.obj.map (U.f k).op y) :
    AtlasLocalClassification D F s := by
  intro T y
  let V := T.affineOpenCover
  choose U hU using fun k : V.I₀ => hc (V.X k) (F.obj.map (V.f k).op y)
  refine ⟨V.openCover.bind U, ?_⟩
  rintro ⟨k, l⟩
  obtain ⟨i, a, ha⟩ := hU k l
  refine ⟨i, a, ?_⟩
  change F.obj.map a.op (s i) = F.obj.map ((U k).f l ≫ V.f k).op y
  rw [sections_on_composite]
  exact ha

private theorem atlasOverlapComparison_all (h : AtlasOverlapComparison D F s)
    {T : Scheme.{0}} {i j : D.J} (a : T ⟶ D.U i) (b : T ⟶ D.U j) :
    F.obj.map a.op (s i) = F.obj.map b.op (s j) ↔ a ≫ D.ι i = b ≫ D.ι j := by
  let U := T.affineOpenCover
  constructor
  · intro he
    apply U.openCover.hom_ext
    intro k
    change U.I₀ at k
    have hk := congrArg (F.obj.map (U.f k).op) he
    change U.f k ≫ (a ≫ D.ι i) = U.f k ≫ (b ≫ D.ι j)
    simp only [← sections_on_composite] at hk
    simpa only [Category.assoc] using (h (U.X k) i j (U.f k ≫ a) (U.f k ≫ b)).mp hk
  · intro he
    apply section_ext_cover F U.openCover
    intro k
    change U.I₀ at k
    change F.obj.map (U.f k).op _ = F.obj.map (U.f k).op _
    simp only [← sections_on_composite]
    apply (h (U.X k) i j (U.f k ≫ a) (U.f k ≫ b)).mpr
    simp only [Category.assoc, he]

variable (h : AtlasOverlapComparison D F s)

/-- The universal section obtained by gluing the chart sections. -/
def atlasUniversalSection : F.obj.obj (op D.glued) :=
  D.sheafValGluedMk (F := F) s fun i j =>
    (atlasOverlapComparison_all D F s h (D.f i j) (D.t i j ≫ D.f j i)).mpr
      ((D.glue_condition i j).symm.trans (Category.assoc _ _ _).symm)

@[simp]
theorem atlasUniversalSection_chart (i : D.J) :
    F.obj.map (D.ι i).op (atlasUniversalSection D F s h) = s i :=
  D.sheafValGluedMk_val (F := F) s _ i

/-- Evaluation at the universal section by a test morphism. -/
def atlasEvaluate {T : Scheme.{0}} (a : T ⟶ D.glued) : F.obj.obj (op T) :=
  F.obj.map a.op (atlasUniversalSection D F s h)

@[simp]
theorem atlasEvaluate_comp {S T : Scheme.{0}} (a : S ⟶ T) (b : T ⟶ D.glued) :
    atlasEvaluate D F s h (a ≫ b) = F.obj.map a.op (atlasEvaluate D F s h b) :=
  sections_on_composite F a b _

@[simp]
theorem atlasEvaluate_chart {T : Scheme.{0}} (i : D.J) (a : T ⟶ D.U i) :
    atlasEvaluate D F s h (a ≫ D.ι i) = F.obj.map a.op (s i) := by
  rw [atlasEvaluate, sections_on_composite, atlasUniversalSection_chart]

private theorem atlasEvaluate_injective {T : Scheme.{0}} :
    Function.Injective (atlasEvaluate D F s h (T := T)) := by
  intro a b hab
  let U : T.OpenCover.{0} := D.openCover.pullback₁ a
  apply U.hom_ext
  intro i
  change D.J at i
  let V : (U.X i).OpenCover.{0} := D.openCover.pullback₁ (U.f i ≫ b)
  apply V.hom_ext
  intro j
  change D.J at j
  let p : V.X j ⟶ D.U i := V.f j ≫ pullback.snd a (D.ι i)
  let q : V.X j ⟶ D.U j := pullback.snd (U.f i ≫ b) (D.ι j)
  have hp : p ≫ D.ι i = V.f j ≫ (U.f i ≫ a) := by
    simp only [p, Category.assoc]
    congr 1
    exact pullback.condition.symm
  have hq : q ≫ D.ι j = V.f j ≫ (U.f i ≫ b) :=
    pullback.condition.symm
  have he : p ≫ D.ι i = q ≫ D.ι j := by
    apply (atlasOverlapComparison_all D F s h p q).mp
    calc
      F.obj.map p.op (s i) = atlasEvaluate D F s h (p ≫ D.ι i) :=
        (atlasEvaluate_chart D F s h i p).symm
      _ = atlasEvaluate D F s h (V.f j ≫ (U.f i ≫ a)) :=
        congrArg (atlasEvaluate D F s h) hp
      _ = atlasEvaluate D F s h (V.f j ≫ (U.f i ≫ b)) := by
        simp only [atlasEvaluate_comp, hab]
      _ = atlasEvaluate D F s h (q ≫ D.ι j) :=
        congrArg (atlasEvaluate D F s h) hq.symm
      _ = F.obj.map q.op (s j) := atlasEvaluate_chart D F s h j q
  exact hp.symm.trans (he.trans hq)

private theorem atlasEvaluate_surjective (hcover : AtlasLocalClassification D F s)
    {T : Scheme.{0}} : Function.Surjective (atlasEvaluate D F s h (T := T)) := by
  intro y
  obtain ⟨U, hy⟩ := hcover T y
  choose i a ha using hy
  have hw (k l : U.I₀) :
      pullback.fst (U.f k) (U.f l) ≫ (a k ≫ D.ι (i k)) =
        pullback.snd (U.f k) (U.f l) ≫ (a l ≫ D.ι (i l)) := by
    simp only [← Category.assoc]
    apply (atlasOverlapComparison_all D F s h _ _).mp
    rw [sections_on_composite, sections_on_composite, ha, ha,
      ← sections_on_composite, ← sections_on_composite, pullback.condition]
  let m := U.glueMorphisms (fun k => a k ≫ D.ι (i k)) hw
  refine ⟨m, section_ext_cover F U ?_⟩
  intro k
  have hm : U.f k ≫ m = a k ≫ D.ι (i k) := U.ι_glueMorphisms _ hw k
  rw [← atlasEvaluate_comp D F s h, hm, atlasEvaluate_chart]
  exact ha k

/-- The specified glued scheme represents the sheaf once the affine overlap
comparison and local classification are available. -/
def atlasSectionEquiv (hcover : AtlasLocalClassification D F s) (T : Scheme.{0}) :
    (T ⟶ D.glued) ≃ F.obj.obj (op T) :=
  Equiv.ofBijective _ ⟨atlasEvaluate_injective D F s h, atlasEvaluate_surjective D F s h hcover⟩

/-- The equivalence commutes with arbitrary test morphisms. -/
theorem atlasSectionEquiv_naturality (hcover : AtlasLocalClassification D F s)
    {S T : Scheme.{0}} (a : S ⟶ T) (b : T ⟶ D.glued) :
    atlasSectionEquiv D F s h hcover S (a ≫ b) =
      F.obj.map a.op (atlasSectionEquiv D F s h hcover T b) :=
  atlasEvaluate_comp D F s h a b

/-- The equivalence restricts to the specified classifications on the charts. -/
theorem atlasSectionEquiv_chart (hcover : AtlasLocalClassification D F s)
    {T : Scheme.{0}} (i : D.J) (a : T ⟶ D.U i) :
    atlasSectionEquiv D F s h hcover T (a ≫ D.ι i) = F.obj.map a.op (s i) :=
  atlasEvaluate_chart D F s h i a

/-- If the chart classifications respect the maps to a base scheme, the
assembled equivalence respects them on every test scheme. -/
theorem atlasSectionEquiv_over (hcover : AtlasLocalClassification D F s)
    {B : Scheme.{0}} (p : D.glued ⟶ B)
    (base : ∀ {T : Scheme.{0}}, F.obj.obj (op T) → (T ⟶ B))
    (hbase : ∀ {S T : Scheme.{0}} (a : S ⟶ T) (y : F.obj.obj (op T)),
      base (F.obj.map a.op y) = a ≫ base y)
    (hchart : ∀ i : D.J, base (s i) = D.ι i ≫ p)
    {T : Scheme.{0}} (a : T ⟶ D.glued) :
    base (atlasSectionEquiv D F s h hcover T a) = a ≫ p := by
  have hu : base (atlasUniversalSection D F s h) = p := by
    apply D.openCover.hom_ext
    intro i
    change D.ι i ≫ _ = D.ι i ≫ p
    rw [← hbase, atlasUniversalSection_chart, hchart]
  change base (F.obj.map a.op (atlasUniversalSection D F s h)) = a ≫ p
  rw [hbase, hu]

end HilbertQuarter.QuotScheme
