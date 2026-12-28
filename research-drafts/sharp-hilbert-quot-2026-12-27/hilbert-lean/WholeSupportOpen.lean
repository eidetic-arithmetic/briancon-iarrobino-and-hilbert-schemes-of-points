import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # The locus where a finite family stays inside an open -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HilbertQuarter

variable {X Z Y : Scheme} (p : Z ⟶ Y) [IsFinite p] (a : Z ⟶ X)

/-- The open where every point of the finite fiber lies in the
specified ambient open. -/
def wholeSupportOpen (U : X.Opens) : Y.Opens :=
  ⟨(p '' (a ⁻¹' (↑U : Set X)ᶜ))ᶜ,
    (p.isClosedMap _ (U.isOpen.isClosed_compl.preimage a.continuous)).isOpen_compl⟩

@[simp] theorem mem_wholeSupportOpen (U : X.Opens) (y : Y) :
    y ∈ wholeSupportOpen p a U ↔ ∀ z, p z = y → a z ∈ U := by
  change y ∉ p '' (a ⁻¹' (↑U : Set X)ᶜ) ↔ _
  constructor
  · intro hn z hz
    by_contra h
    exact hn ⟨z,h,hz⟩
  · rintro h ⟨z,hz,he⟩
    exact hz (h z he)

theorem wholeSupportOpen_inf (U V : X.Opens) :
    wholeSupportOpen p a (U ⊓ V) = wholeSupportOpen p a U ⊓ wholeSupportOpen p a V := by
  ext y
  change y ∈ wholeSupportOpen p a (U ⊓ V) ↔
    y ∈ wholeSupportOpen p a U ∧ y ∈ wholeSupportOpen p a V
  simp only [mem_wholeSupportOpen]
  exact ⟨fun h => ⟨fun z hz => (h z hz).1,fun z hz => (h z hz).2⟩,
    fun h z hz => ⟨h.1 z hz,h.2 z hz⟩⟩

/-- The whole-support condition commutes with every scheme base change. -/
theorem wholeSupportOpen_pullback {T : Scheme} (f : T ⟶ Y) (U : X.Opens) :
    f ⁻¹ᵁ (wholeSupportOpen p a U) =
      wholeSupportOpen (pullback.snd p f) (pullback.fst p f ≫ a) U := by
  ext t
  change f t ∈ wholeSupportOpen p a U ↔
    t ∈ wholeSupportOpen (pullback.snd p f) (pullback.fst p f ≫ a) U
  simp only [mem_wholeSupportOpen, Scheme.Hom.comp_apply]
  constructor
  · intro h z hz
    apply h (pullback.fst p f z)
    have he : p (pullback.fst p f z) = f (pullback.snd p f z) :=
      congrArg (fun k : pullback p f ⟶ Y => k z) pullback.condition
    exact he.trans (congrArg f hz)
  · intro h z hz
    obtain ⟨w,hleft,hright⟩ := Scheme.Pullback.exists_preimage_pullback z t hz
    simpa only [hleft] using h w hright

end HilbertQuarter
