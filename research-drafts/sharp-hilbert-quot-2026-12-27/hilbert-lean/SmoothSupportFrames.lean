import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A common frame at finitely many fibers over an infinite field -/

open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

universe u

section Avoidance

variable {K M I : Type u} [Field K] [Infinite K] [AddCommGroup M] [Module K M]

/-- Finitely many proper subspaces over an infinite field do not cover the
ambient vector space. -/
theorem exists_avoid_subspaces (s : Finset I) (U : I → Submodule K M)
    (hU : ∀ i ∈ s, U i ≠ ⊤) : ∃ a : M, ∀ i ∈ s, a ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s his ih =>
    obtain ⟨a,ha⟩ := ih fun j hj => hU j (Finset.mem_insert_of_mem hj)
    by_cases hia : a ∈ U i
    · obtain ⟨b,hb⟩ : ∃ b : M, b ∉ U i := by
        by_contra! h
        exact hU i (Finset.mem_insert_self i s) (top_unique fun b _ => h b)
      let Z (j : I) : Set K := {c | a + c • b ∈ U j}
      have hZ (j : I) (hj : j ∈ insert i s) : (Z j).Subsingleton := by
        intro c hc d hd
        by_cases hbj : b ∈ U j
        · have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left (by
            intro h
            exact hb (h ▸ hbj))
          have hmem : a + c • b ∈ U j := hc
          exact (ha j hj' ((U j).add_mem_iff_left ((U j).smul_mem c hbj) |>.mp hmem)).elim
        · by_contra hne
          apply hbj
          have hm := (U j).sub_mem hc hd
          have he : (c-d) • b ∈ U j := by simpa only [sub_smul,add_sub_add_left_eq_sub] using hm
          have h := (U j).smul_mem (c-d)⁻¹ he
          rwa [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),one_smul] at h
      have hfinite : (⋃ j ∈ (↑(insert i s) : Set I), Z j).Finite :=
        (insert i s).finite_toSet.biUnion fun j hj => (hZ j hj).finite
      obtain ⟨c,hc⟩ := hfinite.exists_notMem
      exact ⟨a + c • b,fun j hj h => hc (Set.mem_iUnion₂.mpr ⟨j,hj,h⟩)⟩
    · exact ⟨a,fun j hj => (Finset.mem_insert.mp hj).elim (fun h => h ▸ hia) (ha j)⟩

end Avoidance

section Fibers

variable {K M I : Type u} [Field K] [Infinite K] [AddCommGroup M] [Module K M]
    [Fintype I] {F V : I → Type u}
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, AddCommGroup (V i)]
    [∀ i, Module (F i) (V i)] [∀ i, Module K (V i)] [∀ i, IsScalarTower K (F i) (V i)]

/-- If the images of a common vector space span each fiber, one can choose
one ordered family of global vectors independent in all fibers. -/
theorem exists_simultaneous_independent (f : ∀ i, M →ₗ[K] V i)
    (hspan : ∀ i, Submodule.span (F i) (Set.range (f i)) = ⊤) (e : ℕ)
    (hd : ∀ i, e ≤ Module.finrank (F i) (V i)) :
    ∃ b : Fin e → M, ∀ i, LinearIndependent (F i) (f i ∘ b) := by
  classical
  induction e with
  | zero => exact ⟨Fin.elim0,fun _ => linearIndependent_empty_type⟩
  | succ e ih =>
    obtain ⟨b,hb⟩ := ih (fun i => (Nat.le_succ _).trans (hd i))
    let W (i : I) := Submodule.span (F i) (Set.range (f i ∘ b))
    have hW (i : I) : W i ≠ ⊤ := by
      have he : Module.finrank (F i) (W i) = e := by simpa [W] using finrank_span_eq_card (hb i)
      intro ht
      have hc := hd i
      rw [ht,finrank_top] at he
      omega
    let U (i : I) := (W i).restrictScalars K |>.comap (f i)
    have hU (i : I) : U i ≠ ⊤ := by
      intro ht
      have hle : Submodule.span (F i) (Set.range (f i)) ≤ W i := Submodule.span_le.mpr (by
        rintro _ ⟨a,rfl⟩
        have ha : a ∈ U i := by rw [ht]; trivial
        exact ha)
      rw [hspan i] at hle
      exact hW i (top_unique hle)
    obtain ⟨a,ha⟩ := exists_avoid_subspaces Finset.univ U fun i _ => hU i
    refine ⟨Fin.cons a b,fun i => ?_⟩
    have he : f i ∘ Fin.cons a b = Fin.cons (f i a) (f i ∘ b) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [he,linearIndependent_finCons]
    exact ⟨hb i,ha i (Finset.mem_univ _)⟩

/-- The canonical images of the original vectors span the scalar extension. -/
theorem span_scalarExtension {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] :
    Submodule.span A (Set.range (TensorProduct.mk R A M 1)) = ⊤ := by
  have he := Submodule.baseChange_span (R := R) (A := A) (Set.univ : Set M)
  simpa only [Submodule.span_univ, Submodule.baseChange_top, Set.image_univ] using he.symm

end Fibers

/-- The global sections can be chosen independently of the fiber field
extensions and of their maps from the affine algebra. -/
theorem exists_scalarExtension_frame {K S M I : Type u} [Field K] [Infinite K]
    [CommRing S] [Algebra K S] [AddCommGroup M] [Module S M] [Module K M]
    [IsScalarTower K S M] [Fintype I] (F : I → Type u)
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, Algebra S (F i)]
    [∀ i, IsScalarTower K S (F i)] (e : ℕ)
    (hd : ∀ i, e ≤ Module.finrank (F i) (F i ⊗[S] M)) :
    ∃ b : Fin e → M, ∀ i, LinearIndependent (F i) (fun j => (1 : F i) ⊗ₜ[S] b j) := by
  exact exists_simultaneous_independent
    (fun i => (TensorProduct.mk S (F i) M 1).restrictScalars K)
    (fun _ => span_scalarExtension) e hd

end HilbertQuarter.SmoothJets
