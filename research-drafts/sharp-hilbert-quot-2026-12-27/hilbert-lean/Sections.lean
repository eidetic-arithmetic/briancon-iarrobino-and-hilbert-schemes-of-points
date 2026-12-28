import FlagIndex

/-!
# Choosing a linear section simultaneously along a finite filtration
-/
noncomputable section
namespace HilbertQuarter.Join
open Module
variable {F V W I J : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem section_on (f : V →ₗ[F] W) (A : Submodule F V) :
    ∃ g : W →ₗ[F] V, (∀ b, g b ∈ A) ∧ ∀ b ∈ A.map f, f (g b) = b := by
  let u : A →ₗ[F] A.map f :=
    (f.comp A.subtype).codRestrict _ fun a => ⟨_,a.property,rfl⟩
  have hu : Function.Surjective u := by
    rintro ⟨_,a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨v,hv⟩ := u.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hu)
  obtain ⟨w,hw⟩ := LinearMap.exists_extend v
  refine ⟨A.subtype.comp w,fun b => (w b).property,fun b hb => ?_⟩
  have he : w b = v ⟨b,hb⟩ := LinearMap.congr_fun hw ⟨b,hb⟩
  change f (w b).val = _
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hv ⟨b,hb⟩)

theorem projection (A : Submodule F V) :
    ∃ p : V →ₗ[F] V, (∀ b, p b ∈ A) ∧ ∀ b ∈ A, p b = b := by
  obtain ⟨p,hp,he⟩ := section_on LinearMap.id A
  exact ⟨p,hp,fun b hb => he b ⟨b,hb,rfl⟩⟩

variable {C D : Submodule F (I ⊕ J → F)}

theorem split (C : Submodule F (I ⊕ J → F)) : ∃ Z, Splits C Z := by
  obtain ⟨g,hg,he⟩ := section_on left C
  refine ⟨right.comp g,fun a ha => ?_⟩
  have h : graph (right.comp g) a = g a := ext (he a ha).symm rfl
  rw [h]
  exact hg _

theorem compatible {Z : Maps F I J} (hz : Splits C Z) (h : C ≤ D) :
    ∃ Z', Splits D Z' ∧ ∀ a ∈ proj C, Z' a = Z a := by
  obtain ⟨Y,hy⟩ := split D
  obtain ⟨p,hp,he⟩ := projection (proj C)
  let Z' := Z.comp p + Y.comp (LinearMap.id - p)
  refine ⟨Z',fun a ha => ?_,fun a ha => by simp [Z',he a ha]⟩
  have hh : a - p a ∈ proj D := (proj D).sub_mem ha (proj_mono h (hp a))
  have hg : graph Z' a = graph Z (p a) + graph Y (a - p a) :=
    ext (by simp) (by simp [Z'])
  rw [hg]
  exact D.add_mem (h (hz _ (hp _))) (hy _ hh)

theorem simultaneous (C : ℕ → Submodule F (I ⊕ J → F)) (hc : Monotone C)
    (s : ℕ) (hs : ∀ t, C t ≤ C s) : ∃ Z, ∀ t, Splits (C t) Z := by
  have aux (k : ℕ) : ∃ Z, ∀ t ≤ k, Splits (C t) Z := by
    induction k with
    | zero =>
      obtain ⟨Z,hZ⟩ := split (C 0)
      exact ⟨Z,fun _ ht => (Nat.eq_zero_of_le_zero ht).symm ▸ hZ⟩
    | succ k ih =>
      obtain ⟨Z,hZ⟩ := ih
      obtain ⟨Y,hY,he⟩ := compatible (hZ k le_rfl) (hc (Nat.le_succ k))
      refine ⟨Y,fun t ht => ?_⟩
      rcases Nat.eq_or_lt_of_le ht with ht | ht
      · exact ht.symm ▸ hY
      intro a ha
      have eq : graph Y a = graph Z a := ext rfl (he a (proj_mono (hc (Nat.le_of_lt_succ ht)) ha))
      rw [eq]
      exact hZ _ (Nat.le_of_lt_succ ht) _ ha
  obtain ⟨Z,hZ⟩ := aux s
  refine ⟨Z,fun t => ?_⟩
  rcases le_total t s with ht | ht
  · exact hZ _ ht
  · rw [le_antisymm (hs t) (hc ht)]
    exact hZ _ le_rfl

end HilbertQuarter.Join
