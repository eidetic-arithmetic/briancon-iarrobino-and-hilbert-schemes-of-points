import SmoothSupportFrames
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A single principal trivialization at a finite bundle support -/

noncomputable section
open scoped Classical TensorProduct

namespace HilbertQuarter.SmoothJets

universe u
open Matrix Module

section Product

variable {R M N W : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]

private def splitProduct (r : W →ₗ[R] M) (j : M →ₗ[R] W) (h : r.comp j = LinearMap.id) :
    (M × LinearMap.ker r) ≃ₗ[R] W :=
  let q : W →ₗ[R] LinearMap.ker r := (LinearMap.id - j.comp r).codRestrict _ (fun w => by
    change r (w - j (r w)) = 0
    rw [map_sub, show r (j (r w)) = r w from LinearMap.congr_fun h (r w),sub_self])
  LinearEquiv.ofLinearMap (j.coprod (LinearMap.ker r).subtype) (r.prod q)
    (by
      ext w
      change j (r w) + (w - j (r w)) = w
      abel)
    (by
      apply LinearMap.ext
      rintro ⟨m,w⟩
      have hw : r w.val = 0 := w.property
      have hrm : r (j m + w.val) = m := by
        rw [map_add,hw,add_zero]
        exact LinearMap.congr_fun h m
      apply Prod.ext
      · exact hrm
      · apply Subtype.ext
        change j m + w.val - j (r (j m + w.val)) = w.val
        rw [hrm]
        abel)

private theorem product_basis_left {I J : Type} (a : I → M) (b : J → N)
    (B : Basis (I ⊕ J) R (M × N))
    (hB : ∀ i, B i = Sum.elim (fun j => (a j,0)) (fun j => (0,b j)) i) :
    ∃ C : Basis I R M, ∀ i, C i = a i := by
  have hi : LinearIndependent R a := by
    apply LinearIndependent.of_comp (LinearMap.inl R M N)
    have h := B.linearIndependent.comp Sum.inl Sum.inl_injective
    convert h using 1
    funext i
    exact (hB (.inl i)).symm
  have hs : Submodule.span R (Set.range a) = ⊤ := by
    have he : Submodule.span R (Set.range B) ≤
        (Submodule.span R (Set.range a)).comap (LinearMap.fst R M N) := Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      cases i with
      | inl i =>
        rw [hB]
        exact Submodule.subset_span (Set.mem_range_self i)
      | inr i =>
        rw [hB]
        exact (Submodule.span R (Set.range a)).zero_mem)
    rw [B.span_eq] at he
    exact top_unique fun m _ => he (show (m,0) ∈ (⊤ : Submodule R (M × N)) from trivial)
  exact ⟨Basis.mk hi hs.ge,fun i => Basis.mk_apply _ _ _⟩

variable {A : Type u} [CommRing A] [Algebra R A] {q : ℕ}

private def tensorSplit (E : (M × N) ≃ₗ[R] (Fin q → R)) :
    ((A ⊗[R] M) × (A ⊗[R] N)) ≃ₗ[A] (Fin q → A) :=
  ((TensorProduct.prodRight R A A M N).symm.trans (E.baseChange R A _ _)).trans
    (TensorProduct.piScalarRight R A A (Fin q))

private theorem tensorSplit_tmul (E : (M × N) ≃ₗ[R] (Fin q → R)) (a : A) (m : M) (n : N) (i : Fin q) :
    tensorSplit E (a ⊗ₜ[R] m,a ⊗ₜ[R] n) i = E (m,n) i • a := by
  simp [tensorSplit,TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]

private theorem mapped_column {e k : ℕ} (E : (M × N) ≃ₗ[R] (Fin q → R))
    (σ : Fin e ⊕ Fin k ≃ Fin q) (u : Fin e → M) (v : Fin k → N) (c : Fin q) :
    (fun i => algebraMap R A (E (Sum.elim (fun j => (u j,0)) (fun j => (0,v j)) (σ.symm c)) i)) =
      tensorSplit E (Sum.elim (fun j => ((1 : A) ⊗ₜ[R] u j,0))
        (fun j => (0,(1 : A) ⊗ₜ[R] v j)) (σ.symm c)) := by
  funext i
  cases h : σ.symm c with
  | inl j =>
    simpa [h,Algebra.smul_def] using (tensorSplit_tmul E (1 : A) (u j) (0 : N) i).symm
  | inr j =>
    simpa [h,Algebra.smul_def] using (tensorSplit_tmul E (1 : A) (0 : M) (v j) i).symm

end Product

section Trivialization

variable {S M I : Type u} [CommRing S] [AddCommGroup M] [Module S M]
    [Module.Finite S M] [Module.Projective S M] [Fintype I]

set_option maxHeartbeats 1300000 in
/-- A finite projective module with the same rank at each point of a finite
support has a global frame that is a basis on one principal neighborhood
of the whole support. The field of coefficients used for selecting the
vectors is the infinite base field. -/
theorem exists_principal_bundle_frame [Nonempty I] (K : Type u) [Field K] [Infinite K] [Algebra K S]
    [Module K M] [IsScalarTower K S M] (F : I → Type u)
    [∀ i, Field (F i)] [∀ i, Algebra K (F i)] [∀ i, Algebra S (F i)]
    [∀ i, IsScalarTower K S (F i)] (e : ℕ)
    (hM : ∀ i, Module.finrank (F i) (F i ⊗[S] M) = e) :
    ∃ (w : Fin e → M) (g : S), (∀ i, algebraMap S (F i) g ≠ 0) ∧
      ∃ b : Basis (Fin e) (Localization.Away g) (Localization.Away g ⊗[S] M),
        ∀ j, b j = (1 : Localization.Away g) ⊗ₜ[S] w j := by
  obtain ⟨q,r,s,_,_,hr⟩ := Module.Finite.exists_comp_eq_id_of_projective S M
  let N := LinearMap.ker r
  let E : (M × N) ≃ₗ[S] (Fin q → S) := splitProduct r s hr
  let : Module.Finite S N := Module.Finite.of_surjective
    ((LinearMap.snd S M N).comp E.symm.toLinearMap)
    (fun a => ⟨E (0,a),by simp⟩)
  let k := q-e
  have hdim (i : I) : e + Module.finrank (F i) (F i ⊗[S] N) = q := by
    have hz := (tensorSplit (A := F i) E).finrank_eq
    rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hM i] at hz
    exact hz
  have heq : e+k = q := by
    have hz := hdim (Classical.arbitrary I)
    unfold k
    omega
  have hN (i : I) : Module.finrank (F i) (F i ⊗[S] N) = k := by
    have hz := hdim i
    omega
  obtain ⟨u,hu⟩ := exists_scalarExtension_frame (K := K) (M := M) F e fun i => (hM i).ge
  obtain ⟨v,hv⟩ := exists_scalarExtension_frame (K := K) (M := N) F k fun i => (hN i).ge
  let σ : Fin e ⊕ Fin k ≃ Fin q := finSumFinEquiv.trans (finCongr heq)
  let D : Matrix (Fin q) (Fin q) S := fun i c =>
    E (Sum.elim (fun j => (u j,0)) (fun j => (0,v j)) (σ.symm c)) i
  let g := D.det
  have hunit (i : I) : algebraMap S (F i) g ≠ 0 := by
    let B := basisOfLinearIndependentOfCardEqFinrank' _ (hu i) (by simp [hM i])
    let C := basisOfLinearIndependentOfCardEqFinrank' _ (hv i) (by simp [hN i])
    let Z := ((B.prod C).reindex σ).map (tensorSplit (A := F i) E)
    have hD : D.map (algebraMap S (F i)) = Z.equivFun.symm.toLinearMap.toMatrix' := by
      ext a c
      rw [LinearMap.toMatrix'_apply]
      have hz : Z.equivFun.symm (Pi.single c 1) = Z c := by simp [Basis.equivFun_symm_apply]
      rw [LinearEquiv.coe_coe,hz]
      have hm := congrFun (mapped_column (A := F i) E σ u v c) a
      simp only [Z,Basis.map_apply,Basis.reindex_apply,Basis.prod_apply] at *
      refine hm.trans ?_
      cases h : σ.symm c <;>
        simp [B,C,coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [show algebraMap S (F i) g = (D.map (algebraMap S (F i))).det from (RingHom.map_det _ _)]
    rw [hD]
    apply Matrix.det_ne_zero_of_left_inverse (B := Z.equivFun.toLinearMap.toMatrix')
    rw [← LinearMap.toMatrix'_comp,LinearEquiv.comp_symm,LinearMap.toMatrix'_id]
  refine ⟨u,g,hunit,?_⟩
  let A := Localization.Away g
  let Q := D.map (algebraMap S A)
  have hQ : IsUnit Q.det := by
    have hh : algebraMap S A D.det = Q.det := RingHom.map_det _ _
    exact hh ▸ IsLocalization.Away.algebraMap_isUnit g
  let Qe := Matrix.toLin'OfInv (Matrix.nonsing_inv_mul Q hQ) (Matrix.mul_nonsing_inv Q hQ)
  let Z := (((Pi.basisFun A (Fin q)).map Qe).map (tensorSplit (A := A) E).symm).reindex σ.symm
  apply product_basis_left (fun j => (1 : A) ⊗ₜ[S] u j) (fun j => (1 : A) ⊗ₜ[S] v j) Z
  intro a
  apply (tensorSplit (A := A) E).injective
  simp only [Z,Basis.reindex_apply,Basis.map_apply,LinearEquiv.apply_symm_apply,Equiv.symm_symm,
    Pi.basisFun_apply]
  have hm := mapped_column (A := A) E σ u v (σ a)
  rw [Equiv.symm_apply_apply] at hm
  change Q.toLin' (Pi.single (σ a) 1) = _
  rw [Matrix.toLin'_apply,Matrix.mulVec_single_one]
  funext i
  change algebraMap S A (D i (σ a)) = _
  simpa only [D,Equiv.symm_apply_apply] using congrFun hm i

/-- Principal simultaneous trivialization at specified field-valued
points of the affine base. -/
theorem exists_principal_bundle_frame_at_points {K F : Type u} [Field K] [Infinite K]
    [Algebra K S] [Field F] [Algebra K F] (x : I → S →ₐ[K] F) (e : ℕ)
    (hM : ∀ i, let _ := (x i).toRingHom.toAlgebra; Module.finrank F (F ⊗[S] M) = e) :
    ∃ (w : Fin e → M) (g : S), (∀ i, x i g ≠ 0) ∧
      ∃ b : Basis (Fin e) (Localization.Away g) (Localization.Away g ⊗[S] M),
        ∀ j, b j = (1 : Localization.Away g) ⊗ₜ[S] w j := by
  rcases isEmpty_or_nonempty I with hi | hi
  · let := hi
    let A := Localization.Away (0 : S)
    have hz : (0 : A) = 1 := isUnit_zero_iff.mp (by
      simpa only [map_zero] using IsLocalization.Away.algebraMap_isUnit (0 : S) (S := A))
    let : Subsingleton A := subsingleton_of_zero_eq_one hz
    let : Subsingleton (A ⊗[S] M) := ⟨fun a b => by
      have hall (z : A ⊗[S] M) : z = 0 := by rw [← one_smul A z,← hz,zero_smul]
      exact (hall a).trans (hall b).symm⟩
    refine ⟨fun _ => 0,0,fun i => isEmptyElim i,?_⟩
    exact ⟨Basis.ofRepr (LinearEquiv.ofSubsingleton (R := A) _ _),fun _ => Subsingleton.elim _ _⟩
  · let := hi
    let G : I → Type u := fun _ => F
    let hA (i : I) : Algebra S (G i) := (x i).toRingHom.toAlgebra
    let hT (i : I) : let _ := hA i; IsScalarTower K S (G i) := by
      let := hA i
      exact IsScalarTower.of_algebraMap_eq fun a => ((x i).commutes a).symm
    let : Module K M := Module.compHom M (algebraMap K S)
    let : IsScalarTower K S M := IsScalarTower.of_compHom K S M
    exact @exists_principal_bundle_frame S M I _ _ _ _ _ _ _ K _ _ _ _ _ G _ _ hA hT e hM

end Trivialization

end HilbertQuarter.SmoothJets
