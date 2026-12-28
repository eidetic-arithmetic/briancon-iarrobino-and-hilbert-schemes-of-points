import Coordinates

/-!
# Descent of subspaces by linear maps on the coefficient field

A subspace is defined over E if applying any E-linear endomorphism of
the extension field coordinate by coordinate preserves it. Equivalently,
every normalized coordinate matrix of the subspace has entries in E.
This test commutes with simultaneous linear equations and projections.
-/
noncomputable section
namespace HilbertQuarter.Plucker
open Matrix Parameters
variable {K L I J H : Type} [Field K] [Field L] [Algebra K L]

def Defined (E : IntermediateField K L) (W : Submodule L (I → L)) : Prop :=
  ∀ (f : L →ₗ[E] L) v, v ∈ W → f ∘ v ∈ W

theorem scalar_mem (E : IntermediateField K L) (x : L) :
    x ∈ E ↔ ∀ f : L →ₗ[E] L, f x = x * f 1 := by
  constructor
  · intro h f
    let a : E := ⟨x,h⟩
    have he := f.map_smul a (1 : L)
    simpa [Algebra.smul_def,a] using he
  · intro h
    let i := Algebra.linearMap E L
    obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective i
      (LinearMap.ker_eq_bot.mpr (algebraMap E L).injective)
    have hr1 : i (r 1) = 1 := by
      have he : r (i 1) = 1 := LinearMap.congr_fun hr 1
      simpa [i] using congrArg i he
    have he := h (i.comp r)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hr1,mul_one] at he
    exact he ▸ (show i (r x) ∈ E from (r x).property)

theorem commute_scalar {E : IntermediateField K L} (f : L →ₗ[E] L) {a : L}
    (ha : a ∈ E) (x : L) : f (a * x) = a * f x :=
  f.map_smul (⟨a,ha⟩ : E) x

theorem commute_matrix [Fintype J] {E : IntermediateField K L}
    {X : Matrix I J L} (h : ∀ i j, X i j ∈ E)
    (f : L →ₗ[E] L) (v : J → L) : f ∘ (X *ᵥ v) = X *ᵥ (f ∘ v) := by
  funext i
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum]
  exact Finset.sum_congr rfl fun j _ => commute_scalar f (h i j) _

theorem defined_range [Fintype J] {E : IntermediateField K L} {X : Matrix I J L}
    (h : ∀ i j, X i j ∈ E) : Defined E (space X) := by
  rintro f _ ⟨v,rfl⟩
  exact ⟨f ∘ v,(commute_matrix h f v).symm⟩

theorem defined_iff [Fintype J] [DecidableEq J] (E : IntermediateField K L)
    {p : J → I} {X : Matrix I J L} (hp : rows p X = 1) :
    Defined E (space X) ↔ ∀ i j, X i j ∈ E := by
  refine ⟨fun h i j => (scalar_mem E _).mpr fun f => ?_,defined_range⟩
  have hv := expand hp (h f _ (column X j))
  have he : (f ∘ X.col j) ∘ p = Pi.single j (f 1) := by
    funext k
    have hkj : X (p k) j = if k = j then 1 else 0 := by
      change rows p X k j = _
      rw [hp,Matrix.one_apply]
    simp [hkj,Pi.single_apply,apply_ite f]
  rw [he,mulVec_single] at hv
  exact congrFun hv.symm i

namespace Defined
variable {E : IntermediateField K L} {W V : Submodule L (I → L)}

theorem top : Defined E (⊤ : Submodule L (I → L)) := fun _ _ _ => trivial

theorem bot : Defined E (⊥ : Submodule L (I → L)) := by
  intro f v hv
  rw [Submodule.mem_bot] at hv ⊢
  ext
  simp [hv]

theorem inf (h : Defined E W) (g : Defined E V) : Defined E (W ⊓ V) :=
  fun f v hv => ⟨h f v hv.1,g f v hv.2⟩

theorem sup (h : Defined E W) (g : Defined E V) : Defined E (W ⊔ V) := by
  intro f v hv
  obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp hv
  exact Submodule.mem_sup.mpr ⟨_,h f w hw,_,g f u hu,by ext; simp⟩

theorem map (h : Defined E W) (T : (I → L) →ₗ[L] (J → L))
    (c : ∀ (f : L →ₗ[E] L) v, f ∘ T v = T (f ∘ v)) : Defined E (W.map T) := by
  rintro f _ ⟨v,hv,rfl⟩
  exact ⟨_,h f v hv,(c f v).symm⟩

theorem comap (h : Defined E W) (T : (J → L) →ₗ[L] (I → L))
    (c : ∀ (f : L →ₗ[E] L) v, f ∘ T v = T (f ∘ v)) : Defined E (W.comap T) := by
  intro f v hv
  change T (f ∘ v) ∈ W
  rw [← c]
  exact h f _ hv

theorem ker (T : (I → L) →ₗ[L] (J → L))
    (c : ∀ (f : L →ₗ[E] L) v, f ∘ T v = T (f ∘ v)) : Defined E (LinearMap.ker T) :=
  bot.comap T c

end Defined
end HilbertQuarter.Plucker
