import QuotGrassmannian
import MeshGrassmannianMarking
import AffineTestComparison

/-! # Scheme map of the fixed socle-plane family -/

noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Module

namespace HilbertQuarter.Mesh
open ChartRing Monomial PolyModule QuotFunctor QuotScheme
attribute [local instance] varType

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    {b q e m : ℕ} [Module (Pol K m) M] [IsScalarTower K (Pol K m) M]
    (i : (Fin b → K) →ₗ[K] M) (hi : Function.Injective i)
    (hzero : ∀ j, (moduleCoordinates K M m j).comp i = 0)
    (p : (Fin e → Pol K m) →ₗ[Pol K m] M) (hp : Function.Surjective p)
    (J : Ideal (Pol K m)) (hJ : ∀ z ∈ J, ∀ x : M, z • x = 0)

local notation "X" => grassmannianScheme K b q
local notation "D" => presentedConditions (e := e)
  (n := q + (finrank K M - finrank K (Fin b → K))) J

private abbrev grassmannianCoefficients {A : CommRingCat}
    (f : Spec A ⟶ grassmannianScheme K b q) : Algebra K A :=
  (Spec.preimage (f ≫ grassmannianBase K b q)).hom.toAlgebra

private def grassmannianAffinePoint {A : CommRingCat}
    (f : Spec A ⟶ grassmannianScheme K b q) :
    let _ := grassmannianCoefficients f
    AffinePresentedPoints (A := A) (e := b) (n := q) (grassmannianIdeal K) := by
  let _ := grassmannianCoefficients f
  exact ⟨f, (Spec.map_preimage (f ≫ grassmannianBase K b q)).symm⟩

private def grassmannianTestMap (A : CommRingCat) (f : Spec A ⟶ X) : Spec A ⟶ (D).cutScheme :=
  let _ := grassmannianCoefficients f
  (grassmannianMarkedPoint i hi hzero p J hJ hp
    (grassmannianAffineEquiv (grassmannianAffinePoint f))).val

private theorem grassmannianTestMap_natural {A B : CommRingCat} (u : B ⟶ A) (f : Spec B ⟶ X) :
    grassmannianTestMap i hi hzero p hp J hJ A (Spec.map u ≫ f) =
      Spec.map u ≫ grassmannianTestMap i hi hzero p hp J hJ B f := by
  let g := Spec.map u ≫ f
  let _ : Algebra K B := grassmannianCoefficients f
  let _ : Algebra K A := grassmannianCoefficients g
  let j : B →ₐ[K] A := ⟨u.hom, fun x => by
    change u.hom ((Spec.preimage (f ≫ grassmannianBase K b q)).hom x) =
      (Spec.preimage (g ≫ grassmannianBase K b q)).hom x
    rw [show g ≫ grassmannianBase K b q = Spec.map u ≫ (f ≫ grassmannianBase K b q)
      from Category.assoc _ _ _]
    rw [Spec.preimage_comp, Spec.preimage_map]
    rfl⟩
  have hs : grassmannianAffinePoint g =
      changeAffinePresentedPoint (grassmannianIdeal K) j (grassmannianAffinePoint f) :=
    Subtype.ext rfl
  have ht := congrArg Subtype.val (grassmannianMarkedPoint_natural i hi hzero p J hJ hp j
    (grassmannianAffineEquiv (grassmannianAffinePoint f)))
  change (grassmannianMarkedPoint i hi hzero p J hJ hp
    (grassmannianAffineEquiv (grassmannianAffinePoint g))).val = _
  rw [hs, grassmannianAffineEquiv_natural]
  exact ht.symm

/-- The Grassmannian family of socle relation planes is an actual scheme
map to the presented Quot scheme. -/
def grassmannianSocleFamilyMap : grassmannianScheme K b q ⟶ (D).cutScheme :=
  affineTestMorphism (grassmannianTestMap i hi hzero p hp J hJ)
    (grassmannianTestMap_natural i hi hzero p hp J hJ)

theorem grassmannianSocleFamilyMap_affine {A : CommRingCat} (f : Spec A ⟶ X) :
    f ≫ grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ =
      grassmannianTestMap i hi hzero p hp J hJ A f :=
  affineTestMorphism_apply (grassmannianTestMap i hi hzero p hp J hJ)
    (grassmannianTestMap_natural i hi hzero p hp J hJ) f


/-- The Grassmannian family map preserves the ground-field structure map. -/
theorem grassmannianSocleFamilyMap_over :
    grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ ≫ (D).cutBase =
      grassmannianBase K b q := by
  let U := (grassmannianScheme K b q).affineOpenCover
  apply U.openCover.hom_ext
  intro a
  change U.f a ≫ (grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ ≫ (D).cutBase) =
    U.f a ≫ grassmannianBase K b q
  rw [← Category.assoc, grassmannianSocleFamilyMap_affine]
  let _ := grassmannianCoefficients (U.f a)
  let f := grassmannianAffinePoint (U.f a)
  exact (grassmannianMarkedPoint i hi hzero p J hJ hp (grassmannianAffineEquiv f)).property.trans
    f.property.symm


/-- On every affine test algebra, the family map is the marked quotient
with the chosen plane as its added relation kernel. -/
theorem grassmannianSocleFamilyMap_affine_point {A : CommRingCat} [instA : Algebra K A]
    (f : AffinePresentedPoints (A := A) (e := b) (n := q) (grassmannianIdeal K)) :
    f.val ≫ grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ =
      (grassmannianMarkedPoint i hi hzero p J hJ hp (grassmannianAffineEquiv f)).val := by
  refine (grassmannianSocleFamilyMap_affine i hi hzero p hp J hJ f.val).trans ?_
  obtain ⟨f, hf⟩ := f
  have hg : instA = grassmannianCoefficients f := by
    apply Algebra.algebra_ext
    intro c
    change algebraMap K A c = (Spec.preimage (f ≫ grassmannianBase K b q)).hom c
    change f ≫ grassmannianBase K b q = Spec.map (CommRingCat.ofHom (algebraMap K A)) at hf
    rw [hf, Spec.preimage_map]
    rfl
  cases hg
  rfl

/-- Recovering the relation plane on affine tests makes the family map
a monomorphism of schemes. -/
theorem grassmannianSocleFamilyMap_mono :
    Mono (grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ) := by
  let F := grassmannianSocleFamilyMap (q := q) i hi hzero p hp J hJ
  have hF : F ≫ (D).cutBase = grassmannianBase K b q :=
    grassmannianSocleFamilyMap_over i hi hzero p hp J hJ
  constructor
  intro T f g h
  let U := T.affineOpenCover
  apply U.openCover.hom_ext
  intro a
  let fₐ := U.f a ≫ f
  let gₐ := U.f a ≫ g
  have he : fₐ ≫ F = gₐ ≫ F := by
    simpa only [fₐ, gₐ, Category.assoc] using congrArg (fun z => U.f a ≫ z) h
  have hb : fₐ ≫ grassmannianBase K b q = gₐ ≫ grassmannianBase K b q := by
    rw [← hF, ← Category.assoc, ← Category.assoc, he]
  let _ := grassmannianCoefficients fₐ
  let f' := grassmannianAffinePoint fₐ
  let g' : AffinePresentedPoints (A := U.X a) (e := b) (n := q) (grassmannianIdeal K) :=
    ⟨gₐ, hb.symm.trans f'.property⟩
  have hpoint : grassmannianMarkedPoint i hi hzero p J hJ hp (grassmannianAffineEquiv f') =
      grassmannianMarkedPoint i hi hzero p J hJ hp (grassmannianAffineEquiv g') := by
    apply Subtype.ext
    exact (grassmannianSocleFamilyMap_affine_point i hi hzero p hp J hJ f').symm.trans
      (he.trans (grassmannianSocleFamilyMap_affine_point i hi hzero p hp J hJ g'))
  exact congrArg Subtype.val (grassmannianAffineEquiv.injective
    (grassmannianMarkedPoint_injective i hi hzero p J hJ hp hpoint))

end HilbertQuarter.Mesh
