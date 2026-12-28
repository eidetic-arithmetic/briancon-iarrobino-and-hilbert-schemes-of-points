import Fresh

/-!
# Specializing a projective family to the origin of a parameter line

Let y be a homogeneous tuple normalized to one in some coordinate.
Work in K[t,Z y] inside L[Z]. Evaluation at Z = 0 lands in K[t],
so the cone has a rational point above t = 0. This construction keeps
all its equations, even when a normalized coordinate acquires a pole.
-/
noncomputable section
namespace HilbertQuarter.Cone
open Algebra Polynomial Set Parameters
open scoped Polynomial
variable (K : Type) [Field K] {L I : Type} [Field L] [Algebra K L] (t : L) (y : I → L)

def data : Unit ⊕ I → L[X] := Sum.elim (fun _ => C t) (fun i => X * C (y i))

abbrev B := adjoin K (range (data t y))

def gen (i : Unit ⊕ I) : B K t y := ⟨data t y i,subset_adjoin (mem_range_self i)⟩

abbrev param := gen K t y (.inl ())
abbrev hom (i : I) := gen K t y (.inr i)

theorem zero (ht : Transcendental K t) :
    ∃ o : B K t y →ₐ[K] K, o (param K t y) = 0 := by
  let u := fun _ : Unit => t
  have hu : AlgebraicIndependent K u := algebraicIndependent_unique_type_iff.mpr ht
  let S := adjoin K (range u)
  let e := (Polynomial.aeval (0 : L) (R := L)).restrictScalars K
  have h : B K t y ≤ S.comap e := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    change e (data t y i) ∈ S
    cases i with
    | inl j =>
      have : t ∈ S := subset_adjoin (mem_range_self (f := u) j)
      simpa [data,e] using this
    | inr j => simp [data,e]
  let p : B K t y →ₐ[K] S := (e.comp (B K t y).val).codRestrict S (fun x => h x.property)
  let o : S →ₐ[K] K := (MvPolynomial.aeval (fun _ : Unit => (0 : K))).comp hu.repr
  have he : hu.repr (p (param K t y)) = MvPolynomial.X () := by
    apply algebraicIndependent_iff_injective_aeval.mp hu
    rw [hu.aeval_repr,MvPolynomial.aeval_X]
    change e (C t) = t
    simp [e]
  refine ⟨o.comp p,?_⟩
  rw [AlgHom.comp_apply]
  unfold o
  rw [AlgHom.comp_apply,he,MvPolynomial.aeval_X]

theorem lower (i : I) (hi : y i = 1) :
    count K (Sum.elim (fun _ : Unit => t) y) + 1 ≤ trdeg K (B K t y) := by
  let F := Extension L
  let f := IsScalarTower.toAlgHom K L[X] F
  let x := Sum.elim (fun _ : Unit => t) y
  let g := algebraMap L F
  have gC (a : L) : g a = f (C a) := IsScalarTower.algebraMap_apply L L[X] F a
  rw [← count_image K f (IsFractionRing.injective L[X] F) (data t y),
    ← add_fresh K x (trans L)]
  let E := generated K (f ∘ data t y)
  have hc (j : I) : fresh L * g (y j) ∈ E := by
    rw [gC,show fresh L = f X from rfl,← map_mul]
    exact mem K (f ∘ data t y) (.inr j)
  have hz : fresh L ∈ E := by simpa [hi] using hc i
  apply rational
  rintro ((j|j)|j)
  · change g t ∈ E
    rw [gC]
    exact mem K (f ∘ data t y) (.inl ())
  · change g (y j) ∈ E
    have hn : fresh L ≠ 0 := (trans L).ne_zero
    rw [← mul_div_cancel_left₀ (g (y j)) hn]
    exact E.div_mem (hc j) hz
  · exact hz


theorem range_le {A F J : Type} [CommRing A] [Algebra K A] [Field F] [Algebra K F]
    (x : J → A) (f : adjoin K (range x) →ₐ[K] F) (S : Subalgebra K F)
    (h : ∀ j, f ⟨x j,subset_adjoin (mem_range_self j)⟩ ∈ S) :
    f.range ≤ S := by
  let D := adjoin K (range x)
  have hs : D ≤ (S.comap f).map D.val := by
    apply adjoin_le
    rintro _ ⟨j,rfl⟩
    exact ⟨_,h j,rfl⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,hb,he⟩ := hs a.property
  rw [← show b = a from Subtype.ext he]
  exact hb

theorem image {F : Type} [Field F] [Algebra K F] (f : B K t y →ₐ[K] F)
    (ht : f (param K t y) = 0) :
    f.range = adjoin K (range (f ∘ hom K t y)) := by
  let S := adjoin K (range (f ∘ hom K t y))
  apply le_antisymm
  · apply range_le K (data t y) f S
    rintro (j|j)
    · change f (param K t y) ∈ S
      rw [ht]
      exact S.zero_mem
    · exact subset_adjoin (mem_range_self (f := f ∘ hom K t y) j)
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨hom K t y i,rfl⟩

theorem specialize [Finite I] (ht : Transcendental K t) (i : I) (hi : y i = 1) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (f : B K t y →ₐ[K] F),
      f (param K t y) = 0 ∧ count K (Sum.elim (fun _ : Unit => t) y) ≤
        count K (f ∘ hom K t y) := by
  let _ : FiniteType K (B K t y) := FiniteType.adjoin_of_finite (finite_range (data t y))
  obtain ⟨o,ho⟩ := zero K t y ht
  let x := Sum.elim (fun _ : Unit => t) y
  have he : ((count K x).toNat : Cardinal) = count K x :=
    Cardinal.cast_toNat_of_lt_aleph0 (Parameters.finite K x)
  obtain ⟨F,_,_,f,hf,hc⟩ := AffineRank.specialize o (param K t y) ho (d := (count K x).toNat)
    (by rw [he]; exact lower K t y i hi)
  refine ⟨F,inferInstance,inferInstance,f,hf,?_⟩
  rw [he,image K t y f hf] at hc
  exact hc

end HilbertQuarter.Cone
