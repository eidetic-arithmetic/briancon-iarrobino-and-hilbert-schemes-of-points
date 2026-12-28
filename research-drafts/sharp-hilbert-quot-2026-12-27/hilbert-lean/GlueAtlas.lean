import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Properties

/-!
# Gluing schemes by pointwise comparisons

Each chart injects, on maps out of any scheme, into a common set.
The locus where another chart represents the same value is an open
subscheme. These hypotheses give the gluing, including the cocycle.
-/
noncomputable section
namespace HilbertQuarter

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

structure OpenAtlas where
  I : Type u
  U : I → Scheme.{u}
  value : Scheme.{u} → Type u
  point : ∀ {T}, (i : I) → (T ⟶ U i) → value T
  injective : ∀ {T} (i), Function.Injective (point (T := T) i)
  stable : ∀ {T S i j} (a : T ⟶ U i) (b : T ⟶ U j),
    point i a = point j b → ∀ (g : S ⟶ T), point i (g ≫ a) = point j (g ≫ b)
  V : I → I → Scheme.{u}
  ι : ∀ i j, V i j ⟶ U i
  isOpen : ∀ i j, IsOpenImmersion (ι i j)
  other : ∀ i j, ∃ a : V i j ⟶ U j, point i (ι i j) = point j a
  lift : ∀ {T i j} (a : T ⟶ U i) (b : T ⟶ U j),
    point i a = point j b → ∃ z : T ⟶ V i j, z ≫ ι i j = a

namespace OpenAtlas
attribute [instance] isOpen
variable (D : OpenAtlas.{u}) (i j k : D.I)

instance mono : Mono (D.ι i j) := IsOpenImmersion.mono _

def second : D.V i j ⟶ D.U j := (D.other i j).choose

theorem compatible {T} (a : T ⟶ D.V i j) :
    D.point i (a ≫ D.ι i j) = D.point j (a ≫ D.second i j) :=
  D.stable _ _ (D.other i j).choose_spec a

def swap : D.V i j ⟶ D.V j i :=
  (D.lift (D.second i j) (D.ι i j) (D.other i j).choose_spec.symm).choose

@[reassoc (attr := simp)] theorem swap_first :
    D.swap i j ≫ D.ι j i = D.second i j :=
  (D.lift (D.second i j) (D.ι i j) (D.other i j).choose_spec.symm).choose_spec

@[reassoc (attr := simp)] theorem swap_second :
    D.swap i j ≫ D.second j i = D.ι i j := by
  apply D.injective i
  rw [← D.compatible j i,D.swap_first]
  exact (D.other i j).choose_spec.symm

theorem swap_id : D.swap i i = 𝟙 _ := by
  apply (cancel_mono (D.ι i i)).mp
  rw [D.swap_first,Category.id_comp]
  exact D.injective i (D.other i i).choose_spec.symm

instance diagonal : IsIso (D.ι i i) := by
  obtain ⟨z,hz⟩ := D.lift (𝟙 (D.U i)) (𝟙 _) rfl
  refine ⟨z,?_,hz⟩
  apply (cancel_mono (D.ι i i)).mp
  rw [Category.assoc,hz,Category.comp_id,Category.id_comp]

abbrev triple := pullback (D.ι i j) (D.ι i k)
abbrev left : D.triple i j k ⟶ D.V i j := pullback.fst _ _
abbrev right : D.triple i j k ⟶ D.V i k := pullback.snd _ _

theorem agrees :
    D.point j (D.left i j k ≫ D.second i j) =
      D.point k (D.right i j k ≫ D.second i k) := by
  rw [← D.compatible,← D.compatible]
  exact congrArg (D.point i) pullback.condition

def remaining : D.triple i j k ⟶ D.V j k :=
  (D.lift _ _ (D.agrees i j k)).choose

@[reassoc (attr := simp)] theorem remaining_first :
    D.remaining i j k ≫ D.ι j k = D.left i j k ≫ D.second i j :=
  (D.lift _ _ (D.agrees i j k)).choose_spec

@[reassoc (attr := simp)] theorem remaining_second :
    D.remaining i j k ≫ D.second j k = D.right i j k ≫ D.second i k := by
  apply D.injective k
  rw [← D.compatible,D.remaining_first]
  exact D.agrees i j k

def rotate : D.triple i j k ⟶ D.triple j k i :=
  pullback.lift (D.remaining i j k) (D.left i j k ≫ D.swap i j) (by simp)

@[reassoc (attr := simp)] theorem rotate_left :
    D.rotate i j k ≫ D.left j k i = D.remaining i j k :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem rotate_right :
    D.rotate i j k ≫ D.right j k i = D.left i j k ≫ D.swap i j :=
  pullback.lift_snd _ _ _

theorem cocycle :
    D.rotate i j k ≫ D.rotate j k i ≫ D.rotate k i j = 𝟙 _ := by
  apply (cancel_mono (D.left i j k)).mp
  apply (cancel_mono (D.ι i j)).mp
  simp only [Category.assoc,Category.id_comp,D.rotate_left_assoc,D.remaining_first,
    D.remaining_second,D.rotate_right_assoc,D.swap_second]

abbrev glue : Scheme.GlueData.{u} where
  J := D.I
  U := D.U
  V := fun ij => D.V ij.1 ij.2
  f := D.ι
  f_mono := D.mono
  f_id := D.diagonal
  t := D.swap
  t_id := D.swap_id
  t' := D.rotate
  t_fac := D.rotate_right
  cocycle := D.cocycle
  f_open := D.isOpen

theorem glue_equal {T} (a : T ⟶ D.U i) (b : T ⟶ D.U j)
    (h : D.point i a = D.point j b) :
    a ≫ D.glue.ι i = b ≫ D.glue.ι j := by
  obtain ⟨z,hz⟩ := D.lift _ _ h
  have hz' : z ≫ D.second i j = b := by
    apply D.injective j
    rw [← D.compatible,hz,h]
  have he : D.second i j ≫ D.glue.ι j = D.ι i j ≫ D.glue.ι i := by
    rw [← D.swap_first,Category.assoc]
    exact D.glue.glue_condition i j
  rw [← hz,← hz',Category.assoc,Category.assoc,he]

theorem glue_iff {T} (a : T ⟶ D.U i) (b : T ⟶ D.U j) :
    a ≫ D.glue.ι i = b ≫ D.glue.ι j ↔ D.point i a = D.point j b := by
  refine ⟨fun h => ?_,D.glue_equal i j a b⟩
  let lim := D.glue.vPullbackConeIsLimit i j
  let z : T ⟶ D.V i j := PullbackCone.IsLimit.lift lim a b h
  have hz : z ≫ D.ι i j = a := PullbackCone.IsLimit.lift_fst lim a b h
  have hz' : z ≫ D.swap i j ≫ D.ι j i = b := PullbackCone.IsLimit.lift_snd lim a b h
  rw [D.swap_first] at hz'
  rw [← hz,← hz',D.compatible]

theorem dim_points (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, (Order.coheight x : WithBot ℕ∞) := by
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso
    (irreducibleSetEquivPoints (α := X)),Order.krullDim_eq_iSup_coheight]

/-- Passage from affine bounds to the glued scheme needs neither
reducedness nor an irreducible or finite index set. -/
theorem dim_glue :
    topologicalKrullDim D.glue.glued = ⨆ i, topologicalKrullDim (D.U i) := by
  have hopen (j : D.I) : IsOpenImmersion (D.glue.ι j) := D.glue.ι_isOpenImmersion j
  apply le_antisymm
  · rw [dim_points]
    apply iSup_le
    intro x
    obtain ⟨i,y,rfl⟩ := D.glue.ι_jointly_surjective x
    refine le_iSup_of_le i ?_
    rw [dim_points,coheight_eq_of_isOpenImmersion]
    exact le_iSup (fun z : D.U i => (Order.coheight z : WithBot ℕ∞)) y
  · exact iSup_le fun i => (D.glue.ι i).isOpenEmbedding.isInducing.topologicalKrullDim_le

end OpenAtlas
end HilbertQuarter
