import FlagCost

/-!
# A finite replacement for the lattice index calculation

Let P represent a restriction of maps, Phi the commutator and R the
flag records. If the records factor through restriction and every
commutator is a restriction of an allowed map with zero records, the
number of records is bounded by the dimension of a commutant.
-/
namespace HilbertQuarter.LinearIndex
open Module
variable {F V U W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

theorem rank_null (S : Submodule F V) [Module.Finite F S] (f : V →ₗ[F] W) :
    finrank F (S.map f) + finrank F ↥(S ⊓ LinearMap.ker f) = finrank F S := by
  let g := f.comp S.subtype
  have hr : LinearMap.range g = S.map f := by rw [LinearMap.range_comp,S.range_subtype]
  have hk : LinearMap.range (S.subtype.comp (LinearMap.ker g).subtype) = S ⊓ LinearMap.ker f := by
    ext v
    exact ⟨fun ⟨x,hx⟩ => hx ▸ (show x.val.val ∈ S ⊓ LinearMap.ker f from
      ⟨x.val.property,x.property⟩),fun hv => ⟨⟨⟨v,hv.1⟩,hv.2⟩,rfl⟩⟩
  have hi : Function.Injective (S.subtype.comp (LinearMap.ker g).subtype) :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  rw [← hr,← hk,LinearMap.finrank_range_of_inj hi]
  exact g.finrank_range_add_finrank_ker

theorem shrink (H : Submodule F V) [Module.Finite F H]
    (P : V →ₗ[F] U) (R : V →ₗ[F] W)
    (h : ∀ x ∈ H, P x = 0 → R x = 0) :
    finrank F (H.map R) ≤ finrank F (H.map P) := by
  have he : H ⊓ LinearMap.ker P ≤ H ⊓ LinearMap.ker R :=
    fun x hx => ⟨hx.1,h x hx.1 hx.2⟩
  have := Submodule.finrank_mono he
  have := rank_null H R
  have := rank_null H P
  omega

theorem compare (H : Submodule F V) [Module.Finite F H]
    (P : V →ₗ[F] U) (R : V →ₗ[F] W) (T : Module.End F U)
    (h : ∀ x ∈ H, P x = 0 → R x = 0)
    (ht : ∀ x ∈ H, ∃ y ∈ H, R y = 0 ∧ P y = T (P x)) :
    finrank F (H.map R) ≤ finrank F ↥(H.map P ⊓ LinearMap.ker T) := by
  let A := H ⊓ LinearMap.ker R
  have he : A ⊓ LinearMap.ker P = H ⊓ LinearMap.ker P := by
    exact le_antisymm (inf_le_inf_right _ inf_le_left)
      (fun x hx => ⟨⟨hx.1,h x hx.1 hx.2⟩,hx.2⟩)
  have hi : (H.map P).map T ≤ A.map P := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨y,hy,hz,he⟩ := ht x hx
    exact ⟨y,⟨hy,hz⟩,he⟩
  have hm := Submodule.finrank_mono hi
  have hA := rank_null A P
  rw [he] at hA
  have h1 := rank_null H R
  have h2 := rank_null H P
  have h3 := rank_null (H.map P) T
  change _ + finrank F A = _ at h1
  omega

/-- The kernel on an invariant quotient has dimension bounded by the
kernel upstairs. The quotient need not have an equivariant section. -/
theorem quotient (H : Submodule F V) [Module.Finite F H]
    (R : V →ₗ[F] W) (S : Module.End F V) (T : Module.End F W)
    (hs : ∀ x ∈ H, S x ∈ H) (ht : ∀ x ∈ H, R (S x) = T (R x)) :
    finrank F ↥(H.map R ⊓ LinearMap.ker T) ≤ finrank F ↥(H ⊓ LinearMap.ker S) := by
  have he : (H.map R).map T = (H.map S).map R := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,ht x hx⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(ht x hx).symm⟩
  have hi : H.map S ≤ H := by rintro _ ⟨x,hx,rfl⟩; exact hs x hx
  have hk := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker R) hi)
  have h1 := rank_null H S
  have h2 := rank_null H R
  have h3 := rank_null (H.map S) R
  have h4 := rank_null (H.map R) T
  rw [he] at h4
  omega

end HilbertQuarter.LinearIndex
