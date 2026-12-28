import SubspaceCost

/-!
# Parameters of a collection of subspaces and linear parameter bounds

A tuple whose images under all coefficient-field linear maps belong to
an h-dimensional space has transcendence degree at most h. This is also
valid for an infinite tuple and over imperfect fields.
-/
noncomputable section
namespace HilbertQuarter
open Module Plucker Parameters
open scoped Cardinal Classical
variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]

theorem prescribe {V Z : Type} [AddCommGroup V] [AddCommGroup Z] [Module K V] [Module K Z]
    {v : I → V} (h : LinearIndependent K v) (w : I → Z) :
    ∃ f : V →ₗ[K] Z, ∀ i, f (v i) = w i := by
  let b := Basis.span h
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (b.constr K w)
  refine ⟨f,fun i => ?_⟩
  have he := LinearMap.congr_fun hf (b i)
  rw [Basis.constr_basis,LinearMap.comp_apply] at he
  simpa only [b,Basis.span_apply,Submodule.subtype_apply] using he

theorem Parameters.linear (K : Type) [Field K] [Algebra K L] (x : I → L)
    (S : Submodule L (I → L)) [Module.Finite L S] (h : ∀ f : L →ₗ[K] L, f ∘ x ∈ S) :
    count K x ≤ ↑(finrank L S) := by
  obtain ⟨J,u,_,ha,he⟩ := Parameters.basis K x
  let g := (LinearMap.funLeft L L u).comp S.subtype
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨f,hf⟩ := prescribe ha.linearIndependent w
    exact ⟨⟨_,h f⟩,funext hf⟩
  choose v hv using fun i : J => hg (Pi.single i 1)
  have hi : LinearIndependent L v := by
    apply LinearIndependent.of_comp g
    rw [show g ∘ v = fun i => Pi.single i 1 from funext hv]
    exact Pi.linearIndependent_single_one _ _
  let _ : Finite J := hi.finite
  let _ := Fintype.ofFinite J
  rw [← he,Cardinal.mk_fintype]
  exact Nat.cast_le.mpr hi.fintype_card_le_finrank

namespace ChainCost
variable [Fintype I] [DecidableEq I] {C : T → Submodule L (I → L)}

abbrev Labels (C : T → Submodule L (I → L)) := Σ t : T, I × ↥(pivots (C t))
def data (C : T → Submodule L (I → L)) (i : Labels C) := code (C i.1) i.2
def book (K : Type) [Field K] [Algebra K L] (C : T → Submodule L (I → L)) :=
  count K (data C)

theorem over_iff (E : IntermediateField K L) :
    (∀ t, Defined E (C t)) ↔ ∀ i, data C i ∈ E := by
  simp only [Plucker.over_iff]
  exact ⟨fun h i => h i.1 i.2,fun h t i => h ⟨t,i⟩⟩

theorem over (K : Type) [Field K] [Algebra K L] (C : T → Submodule L (I → L)) :
    ∀ t, Defined (generated K (data C)) (C t) :=
  (over_iff _).mpr (Parameters.mem _ _)

theorem record {x : J → L} (h : ∀ t, Defined (generated K x) (C t)) :
    book K C ≤ count K x := rational ((over_iff _).mp h)

theorem member (K : Type) [Field K] [Algebra K L] (C : T → Submodule L (I → L)) (t : T) :
    cost K (C t) ≤ book K C := rational_cost (over K C t)

theorem constant (K T : Type) [Field K] [Algebra K L] (W : Submodule L (I → L)) :
    book K (fun _ : T => W) ≤ cost K W := record fun _ => Plucker.over K W

theorem subfamily (K : Type) [Field K] [Algebra K L]
    {D : J → Submodule L (I → L)} (h : ∀ t, ∃ j, C t = D j) :
    book K C ≤ book K D := by
  apply record
  intro t
  obtain ⟨j,hj⟩ := h t
  rw [hj]
  exact over K D _

end ChainCost
end HilbertQuarter
