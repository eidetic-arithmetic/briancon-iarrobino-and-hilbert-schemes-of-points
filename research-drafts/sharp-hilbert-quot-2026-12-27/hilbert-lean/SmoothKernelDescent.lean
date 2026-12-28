import SmoothJetCoordinates
import SmoothAffineLengths
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HilbertQuarter.SmoothJets

open scoped TensorProduct

section Linear

variable {A B M V : Type*} [Field A] [Field B] [AddCommGroup M] [AddCommGroup V]
    [Module A M] [Module B V] {f : A →+* B}

/-- For a finite quotient in the smaller field, coefficient images of a quotient
basis span after extension whenever the original coefficient vectors span. -/
theorem span_image_finrank_le (g : M →ₛₗ[f] V) (hg : Submodule.span B (Set.range g) = ⊤)
    (Q : Submodule A M) [Module.Finite A (M ⧸ Q)] :
    let Q' := Submodule.span B (g '' (Q : Set M))
    Module.Finite B (V ⧸ Q') ∧
      Module.finrank B (V ⧸ Q') ≤ Module.finrank A (M ⧸ Q) := by
  classical
  let Q' := Submodule.span B (g '' (Q : Set M))
  let d := Module.finrank A (M ⧸ Q)
  let b := Module.finBasis A (M ⧸ Q)
  choose v hv using fun i : Fin d => Q.mkQ_surjective (b i)
  let y (i : Fin d) := Q'.mkQ (g (v i))
  let T := Submodule.span B (Set.range y)
  have hcover : T = ⊤ := by
    have hsub : Submodule.span B (Set.range g) ≤ T.comap Q'.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      let z := ∑ i, b.equivFun (Q.mkQ a) i • v i
      have hza : Q.mkQ z = Q.mkQ a := by
        change Q.mkQ (∑ i, b.equivFun (Q.mkQ a) i • v i) = Q.mkQ a
        simp only [map_sum, map_smul, hv]
        exact b.sum_repr _
      have ha : a-z ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp (by
        change Q.mkQ (a-z) = 0
        rw [map_sub, hza, sub_self])
      have ha' : Q'.mkQ (g (a-z)) = 0 :=
        (Submodule.Quotient.mk_eq_zero Q').mpr (Submodule.subset_span ⟨a-z,ha,rfl⟩)
      have he : Q'.mkQ (g a) = Q'.mkQ (g z) := sub_eq_zero.mp (by
        rw [map_sub, map_sub] at ha'
        exact ha')
      change Q'.mkQ (g a) ∈ T
      rw [he]
      change Q'.mkQ (g (∑ i, b.equivFun (Q.mkQ a) i • v i)) ∈ T
      simp only [map_sum, LinearMap.map_smulₛₗ, map_smul]
      exact T.sum_mem fun i _ => T.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    have htop : (⊤ : Submodule B V) ≤ T.comap Q'.mkQ := hg ▸ hsub
    exact top_unique (by
      intro w _
      obtain ⟨a,rfl⟩ := Q'.mkQ_surjective w
      exact htop trivial)
  have hfin : Module.Finite B (V ⧸ Q') := Module.Finite.of_fg_top (by
    rw [← hcover]
    exact Submodule.fg_span (Set.finite_range y))
  exact ⟨hfin, (finrank_le_of_span_eq_top hcover).trans_eq (Fintype.card_fin d)⟩

/-- A containing kernel of the same colength is exactly the extended kernel.
The condition on the scalar map is spanning of the ambient module after extension. -/
theorem span_image_eq_of_finrank (g : M →ₛₗ[f] V) (hg : Submodule.span B (Set.range g) = ⊤)
    (Q : Submodule A M) [Module.Finite A (M ⧸ Q)]
    (N : Submodule B V) [Module.Finite B (V ⧸ N)]
    (hN : ∀ a ∈ Q, g a ∈ N)
    (hdim : Module.finrank B (V ⧸ N) = Module.finrank A (M ⧸ Q)) :
    Submodule.span B (g '' (Q : Set M)) = N := by
  let C := Submodule.span B (g '' (Q : Set M))
  have hl : C ≤ N := Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩; exact hN a ha)
  obtain ⟨hfin, hle⟩ := span_image_finrank_le g hg Q
  let : Module.Finite B (V ⧸ C) := hfin
  have hs := Submodule.factor_surjective hl
  have hr : Module.finrank B (V ⧸ C) = Module.finrank B (V ⧸ N) :=
    (hle.trans_eq hdim.symm).antisymm (LinearMap.finrank_le_finrank_of_surjective hs)
  have hi : Function.Injective (Submodule.factor hl) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mpr hs
  apply hl.antisymm
  intro v hv
  apply (Submodule.Quotient.mk_eq_zero C).mp
  change C.mkQ v = 0
  apply hi
  rw [Submodule.factor_mk, map_zero]
  exact (Submodule.Quotient.mk_eq_zero N).mpr hv

end Linear

section Tensor

variable {K S A B : Type} [Field K] [CommRing S] [Field A] [Field B]
    [Algebra K S] [Algebra K A] [Algebra K B] {e : ℕ}

/-- Scalar extension of the free affine module, as a map semilinear in the field. -/
def coefficientVector (j : A →ₐ[K] B) : (Fin e → A ⊗[K] S) →ₛₗ[j.toRingHom] (Fin e → B ⊗[K] S) where
  toFun p i := coefficientMap j (p i)
  map_add' _ _ := by ext i; simp
  map_smul' a p := by
    ext i
    change coefficientMap j (a • p i) = j a • coefficientMap j (p i)
    simp only [Algebra.smul_def, map_mul]
    congr 1

/-- The field-linear span of the smaller coefficient vectors is the entire free
module after extending the field. -/
theorem span_coefficientVector (j : A →ₐ[K] B) :
    Submodule.span B (Set.range (coefficientVector (S := S) (e := e) j)) = ⊤ := by
  classical
  let W := Submodule.span B (Set.range (coefficientVector (S := S) (e := e) j))
  apply top_unique
  intro v _
  have hsingle (i : Fin e) (b : B ⊗[K] S) : Pi.single i b ∈ W := by
    induction b using TensorProduct.inductionOn with
    | tmul a s =>
      have h : coefficientVector j (Pi.single i ((1 : A) ⊗ₜ[K] s)) =
          Pi.single i ((1 : B) ⊗ₜ[K] s) := by
        ext k
        change coefficientMap j ((Pi.single i ((1 : A) ⊗ₜ[K] s) : Fin e → A ⊗[K] S) k) = _
        by_cases hk : k=i
        · subst k
          simp [coefficientMap]
        · simp [Pi.single_eq_of_ne hk]
      have he : Pi.single i (a ⊗ₜ[K] s) = a •
          (Pi.single i ((1 : B) ⊗ₜ[K] s) : Fin e → B ⊗[K] S) := by
        ext k
        by_cases hk : k=i
        · subst k
          simp [TensorProduct.smul_tmul']
        · simp [Pi.single_eq_of_ne hk]
      rw [he, ← h]
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    | add x y hx hy =>
      rw [Pi.single_add]
      exact W.add_mem hx hy
  have hv : (∑ i, Pi.single i (v i)) = v := by ext i; simp
  rw [← hv]
  exact W.sum_mem fun i _ => hsingle i (v i)

/-- Distinct sections stay distinct as augmentations of the base-changed algebra. -/
theorem relativeAugmentation_injective :
    Function.Injective (relativeAugmentation (K := K) (S := S) (A := A)) := by
  intro x y h
  ext s
  simpa using AlgHom.congr_fun h ((1 : A) ⊗ₜ[K] s)

/-- Chinese remainder gluing commutes with extension of the coefficient field
when the local quotient kernels extend compatibly. Equality of the local colengths
is enough together with inclusion of the images of their generating vectors. -/
theorem glueSupport_coefficient_span {I : Type} [Fintype I] (j : A →ₐ[K] B)
    (x : I → S →ₐ[K] A) (hx : Function.Injective x) (n : I → ℕ)
    (N : ∀ i, Submodule (Jet (relativeAugmentation (x i)) (n i))
      (Fin e → Jet (relativeAugmentation (x i)) (n i)))
    (N' : ∀ i, Submodule (Jet (relativeAugmentation (j.comp (x i))) (n i))
      (Fin e → Jet (relativeAugmentation (j.comp (x i))) (n i)))
    [∀ i, Module.Finite A ((Fin e → Jet (relativeAugmentation (x i)) (n i)) ⧸ N i)]
    [∀ i, Module.Finite B ((Fin e → Jet (relativeAugmentation (j.comp (x i))) (n i)) ⧸ N' i)]
    (hN : ∀ i v, v ∈ N i → (fun k => coefficientJetMap j (x i) (n i) (v k)) ∈ N' i)
    (hlen : ∀ i, Module.finrank B ((Fin e → Jet (relativeAugmentation (j.comp (x i))) (n i)) ⧸ N' i) =
      Module.finrank A ((Fin e → Jet (relativeAugmentation (x i)) (n i)) ⧸ N i)) :
    let J i := RingHom.ker (relativeAugmentation (x i)).toRingHom ^ n i
    let J' i := RingHom.ker (relativeAugmentation (j.comp (x i))).toRingHom ^ n i
    let W := glueSupport J N
    let W' := glueSupport J' N'
    Submodule.span B (coefficientVector j '' (W : Set (Fin e → A ⊗[K] S))) =
      W'.restrictScalars B := by
  let J i := RingHom.ker (relativeAugmentation (x i)).toRingHom ^ n i
  let J' i := RingHom.ker (relativeAugmentation (j.comp (x i))).toRingHom ^ n i
  let W := glueSupport J N
  let W' := glueSupport J' N'
  have hc : Function.Injective (fun i => j.comp (x i)) := by
    intro i i' h
    exact hx (AlgHom.ext fun s => j.injective (AlgHom.congr_fun h s))
  have hJ : Pairwise fun i i' => IsCoprime (J i) (J i') :=
    pairwise_augmentation_pow _ (relativeAugmentation_injective.comp hx) n
  have hJ' : Pairwise fun i i' => IsCoprime (J' i) (J' i') :=
    pairwise_augmentation_pow _ (relativeAugmentation_injective.comp hc) n
  let EN := glueSupportQuotientEquiv (K := A) J hJ N
  let EN' := glueSupportQuotientEquiv (K := B) J' hJ' N'
  let : Module.Finite A ((Fin e → A ⊗[K] S) ⧸ W) := Module.Finite.equiv EN.symm
  let : Module.Finite B ((Fin e → B ⊗[K] S) ⧸ W') := Module.Finite.equiv EN'.symm
  let R := Submodule.Quotient.restrictScalarsEquiv A W
  let R' := Submodule.Quotient.restrictScalarsEquiv B W'
  let : Module.Finite A ((Fin e → A ⊗[K] S) ⧸ W.restrictScalars A) :=
    Module.Finite.equiv R.symm
  let : Module.Finite B ((Fin e → B ⊗[K] S) ⧸ W'.restrictScalars B) :=
    Module.Finite.equiv R'.symm
  change Submodule.span B (coefficientVector (S := S) (e := e) j ''
    (↑(W.restrictScalars A) : Set (Fin e → A ⊗[K] S))) = _
  refine span_image_eq_of_finrank (coefficientVector j) (span_coefficientVector (S := S) (e := e) j)
    (W.restrictScalars A) (W'.restrictScalars B) ?_ ?_
  · intro v hv
    apply mem_glueSupport.mpr
    intro i
    exact hN i _ (mem_glueSupport.mp hv i)
  · calc
      Module.finrank B ((Fin e → B ⊗[K] S) ⧸ W'.restrictScalars B) =
          ∑ i, Module.finrank B ((Fin e → Jet (relativeAugmentation (j.comp (x i))) (n i)) ⧸ N' i) :=
        R'.finrank_eq.trans (finrank_glueSupport (K := B) J' hJ' N')
      _ = ∑ i, Module.finrank A ((Fin e → Jet (relativeAugmentation (x i)) (n i)) ⧸ N i) :=
        Finset.sum_congr rfl fun i _ => hlen i
      _ = Module.finrank A ((Fin e → A ⊗[K] S) ⧸ W.restrictScalars A) :=
        ((finrank_glueSupport (K := A) J hJ N).symm.trans R.finrank_eq.symm)

end Tensor

end HilbertQuarter.SmoothJets
