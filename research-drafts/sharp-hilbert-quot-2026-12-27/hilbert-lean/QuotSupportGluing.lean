import QuotSupportOverlap

/-! # Gluing maps on the concrete principal support opens -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace HilbertQuarter
open AffineTest

/-- Glue maps from an open cover by testing their agreement only on affine
test schemes. In particular the test rings may be nonreduced. -/
def glueOnAffineTests {X Y : Scheme.{0}} (U : X.OpenCover.{0})
    (f : ∀ i, U.X i ⟶ Y)
    (h : ∀ (A : CommRingCat.{0}) (i j : U.I₀)
      (a : Spec A ⟶ U.X i) (b : Spec A ⟶ U.X j),
      a ≫ U.f i = b ≫ U.f j → a ≫ f i = b ≫ f j) :
    X ⟶ Y :=
  U.glueMorphisms f fun i j => by
    let V := (pullback (U.f i) (U.f j)).affineOpenCover
    apply V.openCover.hom_ext
    intro t
    let a := V.f t ≫ pullback.fst (U.f i) (U.f j)
    let b := V.f t ≫ pullback.snd (U.f i) (U.f j)
    have he : a ≫ U.f i = b ≫ U.f j := by
      simp only [a,b,Category.assoc,pullback.condition]
    change V.f t ≫ (pullback.fst (U.f i) (U.f j) ≫ f i) =
      V.f t ≫ (pullback.snd (U.f i) (U.f j) ≫ f j)
    simpa only [a,b,Category.assoc] using h (V.X t) i j a b he

@[reassoc]
theorem comp_glueOnAffineTests {X Y : Scheme.{0}} (U : X.OpenCover.{0})
    (f : ∀ i, U.X i ⟶ Y)
    (h : ∀ (A : CommRingCat.{0}) (i j : U.I₀)
      (a : Spec A ⟶ U.X i) (b : Spec A ⟶ U.X j),
      a ≫ U.f i = b ≫ U.f j → a ≫ f i = b ≫ f j) (i : U.I₀) :
    U.f i ≫ glueOnAffineTests U f h = f i :=
  U.ι_glueMorphisms _ _ i

/-- If two actual schemes have the same covering patches and the same
overlap relation on affine tests, the patch identifications glue to an
isomorphism. -/
def isoOfAffineTestOverlaps {X Y : Scheme.{0}} (U : X.OpenCover.{0})
    (f : ∀ i, U.X i ⟶ Y) (hf : ∀ i, IsOpenImmersion (f i))
    (hcover : ∀ y : Y, ∃ (i : U.I₀) (u : U.X i), f i u = y)
    (h : ∀ (A : CommRingCat.{0}) (i j : U.I₀)
      (a : Spec A ⟶ U.X i) (b : Spec A ⟶ U.X j),
      a ≫ U.f i = b ≫ U.f j ↔ a ≫ f i = b ≫ f j) :
    X ≅ Y := by
  let V : Y.OpenCover.{0} := {
    I₀ := U.I₀
    X := U.X
    f := f
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun y => by obtain ⟨i,u,hu⟩ := hcover y; exact ⟨i,⟨u,hu⟩⟩,hf⟩ }
  let toY := glueOnAffineTests U f fun A i j a b => (h A i j a b).mp
  let toX := glueOnAffineTests V U.f fun A i j a b => (h A i j a b).mpr
  have hY (i : U.I₀) : U.f i ≫ toY = f i :=
    comp_glueOnAffineTests _ _ _ i
  have hX (i : U.I₀) : f i ≫ toX = U.f i :=
    comp_glueOnAffineTests V _ _ i
  refine ⟨toY,toX,?_,?_⟩
  · apply U.hom_ext
    intro i
    rw [← Category.assoc,hY,hX,Category.comp_id]
  · apply V.hom_ext
    intro i
    change f i ≫ (toX ≫ toY) = f i ≫ 𝟙 Y
    rw [← Category.assoc,hX,hY,Category.comp_id]

namespace QuotScheme
open ChartRing Overlap PolyModule

variable {K : Type} [Field K] {m e n : ℕ} (J : Ideal (Pol K m)) (g : Pol K m)

local notation "U" => principalSupportOpen (e := e) (n := n) J g

/-- Factor the actual principal chart immersion through the glued support
open. -/
def toPrincipalSupportOpen (i : Index m e n) : principalSupportPatch i J g ⟶ U :=
  IsOpenImmersion.lift (U).ι (principalSupportMap J i g)
    (fun x h => by
      change x ∈ (U).ι.opensRange
      rw [Scheme.Opens.opensRange_ι]
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,h⟩)

@[reassoc (attr := simp)]
theorem toPrincipalSupportOpen_ι (i : Index m e n) :
    toPrincipalSupportOpen J g i ≫ (U).ι = principalSupportMap J i g :=
  by
    unfold toPrincipalSupportOpen
    exact IsOpenImmersion.lift_fac _ _ _

instance (i : Index m e n) : IsOpenImmersion (toPrincipalSupportOpen J g i) := by
  let : IsOpenImmersion (toPrincipalSupportOpen J g i ≫ (U).ι) :=
    (toPrincipalSupportOpen_ι J g i).symm ▸ inferInstanceAs (IsOpenImmersion (principalSupportMap J i g))
  exact IsOpenImmersion.of_comp (toPrincipalSupportOpen J g i) (U).ι

/-- The principal support open is covered by the actual localized
normalized charts. -/
def principalSupportCover : (U : Scheme).OpenCover.{0} where
  I₀ := Index m e n
  X := fun i => principalSupportPatch i J g
  f := toPrincipalSupportOpen J g
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,inferInstance⟩
    intro x
    obtain ⟨i,y,hy⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
    refine ⟨i,⟨y,?_⟩⟩
    apply (U).ι.isOpenEmbedding.injective
    change (toPrincipalSupportOpen J g i ≫ (U).ι) y = x.val
    rw [toPrincipalSupportOpen_ι]
    exact hy

/-- A morphism out of the concrete principal support open is determined
by compatible maps from its localized normalized charts. -/
def gluePrincipalSupport {Y : Scheme.{0}} (f : ∀ i : Index m e n, principalSupportPatch i J g ⟶ Y)
    (h : ∀ (A : CommRingCat.{0}) (i j : Index m e n)
      (a : Spec A ⟶ principalSupportPatch i J g) (b : Spec A ⟶ principalSupportPatch j J g),
      a ≫ principalSupportMap J i g = b ≫ principalSupportMap J j g → a ≫ f i = b ≫ f j) :
    (U : Scheme) ⟶ Y :=
  glueOnAffineTests (principalSupportCover J g) f fun A i j a b he =>
    h A i j a b (by
      change a ≫ toPrincipalSupportOpen J g i = b ≫ toPrincipalSupportOpen J g j at he
      have hh := congrArg (fun p : Spec A ⟶ (U : Scheme) => p ≫ (U).ι) he
      have ha := (Category.assoc a (toPrincipalSupportOpen J g i) (U).ι).trans
        (congrArg (fun q => a ≫ q) (toPrincipalSupportOpen_ι J g i))
      have hb := (Category.assoc b (toPrincipalSupportOpen J g j) (U).ι).trans
        (congrArg (fun q => b ≫ q) (toPrincipalSupportOpen_ι J g j))
      exact ha.symm.trans (hh.trans hb))

@[reassoc]
theorem comp_gluePrincipalSupport {Y : Scheme.{0}}
    (f : ∀ i : Index m e n, principalSupportPatch i J g ⟶ Y)
    (h : ∀ (A : CommRingCat.{0}) (i j : Index m e n)
      (a : Spec A ⟶ principalSupportPatch i J g) (b : Spec A ⟶ principalSupportPatch j J g),
      a ≫ principalSupportMap J i g = b ≫ principalSupportMap J j g → a ≫ f i = b ≫ f j)
    (i : Index m e n) :
    toPrincipalSupportOpen J g i ≫ gluePrincipalSupport J g f h = f i :=
  comp_glueOnAffineTests (principalSupportCover J g) _ _ i

end QuotScheme
end HilbertQuarter
