import Mathlib.RingTheory.LocalProperties.Submodule

/-! # Descent of submodules from a finite principal cover -/

noncomputable section
open scoped Classical
open LocalizedModule

namespace HilbertQuarter.PrincipalKernelDescent

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Clearing one denominator recovers membership in the original submodule. -/
theorem exists_power_smul_of_mem_localized' {S V : Type*} [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    (d : R) [IsLocalization.Away d S] (f : M →ₗ[R] V) [IsLocalizedModule.Away d f]
    (Q : Submodule R M) (x : M) (h : f x ∈ Q.localized' S (Submonoid.powers d) f) :
    ∃ k : ℕ, d^k • x ∈ Q := by
  let U := Submonoid.powers d
  obtain ⟨y, hy, t, ht⟩ := (Submodule.mem_localized' S U f Q _).mp h
  rw [← IsLocalizedModule.mk'_one U f x, IsLocalizedModule.mk'_eq_mk'_iff] at ht
  obtain ⟨u, hu⟩ := ht
  obtain ⟨k, hk⟩ := (u * t).property
  refine ⟨k,?_⟩
  change d^k = ((u * t : U) : R) at hk
  rw [hk]
  change (u * t) • x ∈ Q
  rw [mul_smul,hu]
  exact Q.smul_mem _ (Q.smul_mem _ hy)

/-- A numerator belongs to a localized submodule once some power of the
denominator sends it into the original submodule. -/
theorem exists_power_smul_of_mem_away (d : R) (Q : Submodule R M) (x : M)
    (h : mkLinearMap (Submonoid.powers d) M x ∈ Q.localized (Submonoid.powers d)) :
    ∃ k : ℕ, d^k • x ∈ Q :=
  exists_power_smul_of_mem_localized' d (mkLinearMap (Submonoid.powers d) M) Q x h

section LocalModels

variable {I : Type*} {S V : I → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Module (S i) (V i)]
    [∀ i, IsScalarTower R (S i) (V i)]

/-- The original vectors whose images lie in every local submodule. -/
def intersectionOfComaps (f : ∀ i, M →ₗ[R] V i) (N : ∀ i, Submodule (S i) (V i)) :
    Submodule R M :=
  ⨅ i, ((N i).restrictScalars R).comap (f i)

variable [Fintype I] (s : I → R) [∀ i, IsLocalization.Away (s i) (S i)]
    (f : ∀ i, M →ₗ[R] V i) [∀ i, IsLocalizedModule.Away (s i) (f i)]
    (N : ∀ i, Submodule (S i) (V i))

/-- Finite principal descent applies to any choice of local module models. -/
theorem intersectionOfComaps_localized
    (h : ∀ i j (m : M), f i m ∈ N i → ∃ k : ℕ, f j ((s i)^k • m) ∈ N j) (i : I) :
    (intersectionOfComaps f N).localized' (S i) (Submonoid.powers (s i)) (f i) = N i := by
  let U := Submonoid.powers (s i)
  apply le_antisymm
  · exact ((Submodule.localized'gi (S i) U (f i)).gc _ _).mpr
      (iInf_le (fun j => ((N j).restrictScalars R).comap (f j)) i)
  · intro x hx
    obtain ⟨⟨m,t⟩,rfl⟩ := IsLocalizedModule.mk'_surjective U (f i) x
    have hm : f i m ∈ N i := by
      rw [← IsLocalizedModule.mk'_cancel' (f i) m t, Submonoid.smul_def,
        ← algebraMap_smul (S i)]
      exact (N i).smul_mem _ hx
    choose k hk using fun j => h i j m hm
    let l := Finset.univ.sup k
    have hl (j : I) : k j ≤ l := Finset.le_sup (f := k) (Finset.mem_univ j)
    have hm' : (s i)^l • m ∈ intersectionOfComaps f N := by
      rw [intersectionOfComaps, Submodule.mem_iInf]
      intro j
      change f j ((s i)^l • m) ∈ N j
      have hp : (s i)^l = (s i)^(l - k j) * (s i)^(k j) := by
        rw [← pow_add, Nat.sub_add_cancel (hl j)]
      rw [hp, mul_smul, map_smul, ← algebraMap_smul (S j)]
      exact (N j).smul_mem _ (hk j)
    let t' : U := ⟨(s i)^l,⟨l,rfl⟩⟩
    exact ⟨(s i)^l • m, hm', t' * t, IsLocalizedModule.mk'_cancel_left (f i) m t' t⟩

end LocalModels

variable {I : Type*} (s : I → R)
    (N : ∀ i, Submodule (Localization.Away (s i)) (LocalizedModule.Away (s i) M))

local notation "u" => fun i => mkLinearMap (Submonoid.powers (s i)) M

/-- The original vectors whose images lie in all the local submodules. -/
def intersection : Submodule R M :=
  intersectionOfComaps (fun i => u i) N

variable [Fintype I]

/-- Denominator clearing on each overlap suffices to recover the full local
submodule from the common intersection. -/
theorem intersection_localized_of_powers
    (h : ∀ i j (m : M), u i m ∈ N i → ∃ k : ℕ, u j ((s i)^k • m) ∈ N j) (i : I) :
    (intersection s N).localized (Submonoid.powers (s i)) = N i :=
  intersectionOfComaps_localized s (fun i => u i) N h i

/-- Testing each numerator on the common localization gives the
denominator-clearing condition for the finite family. -/
theorem intersection_localized
    (h : ∀ i j (m : M), u i m ∈ N i →
      let d := algebraMap R (Localization.Away (s j)) (s i)
      mkLinearMap (Submonoid.powers d) (LocalizedModule.Away (s j) M) (u j m) ∈
        (N j).localized (Submonoid.powers d)) (i : I) :
    (intersection s N).localized (Submonoid.powers (s i)) = N i := by
  apply intersection_localized_of_powers s N _ i
  intro i j m hm
  obtain ⟨k, hk⟩ := exists_power_smul_of_mem_away _ (N j) _ (h i j m hm)
  refine ⟨k,?_⟩
  rw [map_smul, ← algebraMap_smul (Localization.Away (s j)), map_pow]
  exact hk

omit [Fintype I] in
/-- The reconstructed submodule is unique if the principal opens cover
the affine scheme. -/
theorem intersection_unique (hspan : Ideal.span (Set.range s) = ⊤)
    (Q : Submodule R M)
    (hQ : ∀ i, Q.localized (Submonoid.powers (s i)) = N i)
    (hN : ∀ i, (intersection s N).localized (Submonoid.powers (s i)) = N i) :
    Q = intersection s N := by
  apply Submodule.eq_of_isLocalized'_span (Set.range s) hspan
    (fun r => Localization.Away r.val) (fun r => LocalizedModule.Away r.val M)
    (fun r => mkLinearMap (Submonoid.powers r.val) M)
  rintro ⟨_,⟨i,rfl⟩⟩
  exact (hQ i).trans (hN i).symm

end HilbertQuarter.PrincipalKernelDescent
