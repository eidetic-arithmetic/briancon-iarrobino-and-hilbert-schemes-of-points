import AffineRank
import Mathlib.Data.ENat.Monoid

/-!
# Detecting and specializing dimension by field points

The extension fields may be arbitrary. The range of a point is its
coordinate algebra inside the extension field. It need not be a field.
-/
noncomputable section
namespace HilbertQuarter.AffineRank
open Algebra

variable {K A B L : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field L] [Algebra K L]

theorem range_comp (f : A →ₐ[K] B) (hf : Function.Surjective f) (g : B →ₐ[K] L) :
    (g.comp f).range = g.range := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨f a,rfl⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := hf b
    exact ⟨a,rfl⟩

variable [FiniteType K A] {d : ℕ}

theorem le_of_point (f : A →ₐ[K] L) (h : (d : Cardinal) ≤ trdeg K f.range) :
    (d : WithBot ℕ∞) ≤ ringKrullDim A := by
  let _ := FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  refine le_trans ?_ (ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective)
  rw [(normal K f.range).1,Nat.cast_le]
  apply Nat.cast_le (α := Cardinal) |>.mp
  rwa [Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType]

variable (K) in
theorem point_of_le (h : (d : WithBot ℕ∞) ≤ ringKrullDim A) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (f : A →ₐ[K] L),
      (d : Cardinal) ≤ trdeg K f.range := by
  obtain ⟨p,rfl⟩ := Order.le_krullDim_iff.mp h
  let I := p.head.asIdeal
  let C := A ⧸ I
  have hC : (p.length : WithBot ℕ∞) ≤ ringKrullDim C := by
    rw [show ringKrullDim C = _ from ringKrullDim_quotient I]
    let s : LTSeries (PrimeSpectrum.zeroLocus (↑I : Set A)) :=
      ⟨p.length,fun i => ⟨p i,p.head_le i⟩,fun i => p.step i⟩
    exact Order.LTSeries.length_le_krullDim s
  let F := FractionRing C
  let g : C →ₐ[K] F := IsScalarTower.toAlgHom K C F
  refine ⟨F,inferInstance,inferInstance,g.comp (Ideal.Quotient.mkₐ K I),?_⟩
  rw [range_comp _ (Ideal.Quotient.mkₐ_surjective K I)]
  have inj : Function.Injective g.rangeRestrict := fun _ _ he =>
    IsFractionRing.injective C F (congrArg Subtype.val he)
  refine le_trans ?_ (trdeg_le_of_injective g.rangeRestrict inj)
  rw [(normal K C).1,Nat.cast_le] at hC
  have hr := (Nat.cast_le (α := Cardinal)).mpr hC
  rwa [Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType] at hr

theorem detect :
    (d : WithBot ℕ∞) ≤ ringKrullDim A ↔
      ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (f : A →ₐ[K] L),
        (d : Cardinal) ≤ trdeg K f.range :=
  ⟨point_of_le K,fun ⟨_,_,_,f,h⟩ => le_of_point f h⟩

theorem specialize [IsDomain A] (o : A →ₐ[K] K) (t : A) (ht : o t = 0)
    (h : (d : Cardinal) + 1 ≤ trdeg K A) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (f : A →ₐ[K] L),
      f t = 0 ∧ (d : Cardinal) ≤ trdeg K f.range := by
  let I : Ideal A := Ideal.span {t}
  have hQ : (d : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I) := by
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    refine le_trans ?_ (cut K A o t ht)
    rw [← Nat.cast_succ,Nat.cast_le,← Nat.cast_le (α := Cardinal),Nat.cast_succ,
      Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType]
    exact h
  obtain ⟨F,_,_,g,hg⟩ := point_of_le K hQ
  refine ⟨F,inferInstance,inferInstance,g.comp (Ideal.Quotient.mkₐ K I),?_,?_⟩
  · change g (Ideal.Quotient.mk I t) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t)),map_zero]
  · rwa [range_comp _ (Ideal.Quotient.mkₐ_surjective K I)]

end HilbertQuarter.AffineRank
