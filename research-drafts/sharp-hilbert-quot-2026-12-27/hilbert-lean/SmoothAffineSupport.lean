import SmoothSupportGluing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped BigOperators

namespace HilbertQuarter.SmoothJets

variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {e : ℕ}

local notation "Free" => (Fin e → S)

private theorem algebra_finite_of_action (W : Submodule S Free)
    [Module.Finite K (Free ⧸ W)] :
    Module.Finite K (S ⧸ Module.annihilator S (Free ⧸ W)) := by
  let V := Free ⧸ W
  let ρ : S →ₐ[K] Module.End K V := Algebra.lsmul K K V
  have hker : RingHom.ker ρ.toRingHom = Module.annihilator S V := by
    ext s
    rw [RingHom.mem_ker, Module.mem_annihilator]
    exact ⟨fun h v => LinearMap.congr_fun h v, fun h => LinearMap.ext fun v => h v⟩
  let E := (Ideal.quotientEquivAlgOfEq K hker.symm).trans (Ideal.quotientKerEquivRange ρ)
  have : Module.Finite K ρ.range :=
    Module.Finite.of_injective ρ.range.val.toLinearMap Subtype.val_injective
  exact Module.Finite.equiv E.symm.toLinearEquiv

attribute [local instance] Ideal.Quotient.field

/-- Over an algebraically closed field, the support of a finite affine quotient
is a finite family of rational points. A common power of their maximal ideals
annihilates the quotient after intersecting the powers. -/
theorem exists_affine_support_powers [IsAlgClosed K] (W : Submodule S Free)
    [Module.Finite K (Free ⧸ W)] :
    ∃ (I : Type) (_ : Fintype I) (x : I → S →ₐ[K] K), Function.Injective x ∧
      ∃ d : ℕ, 0 < d ∧
        (⨅ i, RingHom.ker (x i).toRingHom ^ d) • (⊤ : Submodule S Free) ≤ W := by
  classical
  let V := Free ⧸ W
  let U := Module.annihilator S V
  let B := S ⧸ U
  let π := Ideal.Quotient.mkₐ K U
  let : Module.Finite K B := algebra_finite_of_action W
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  let I := MaximalSpectrum B
  let : Fintype I := Fintype.ofFinite _
  let E (i : I) : K ≃ₐ[K] B ⧸ i.asIdeal := by
    let : Module.Finite K (B ⧸ i.asIdeal) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ K i.asIdeal).toLinearMap (Ideal.Quotient.mkₐ_surjective K i.asIdeal)
    have hE : Function.Bijective (algebraMap K (B ⧸ i.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact AlgEquiv.ofBijective (Algebra.ofId K _) hE
  let x (i : I) : S →ₐ[K] K :=
    (E i).symm.toAlgHom.comp ((Ideal.Quotient.mkₐ K i.asIdeal).comp π)
  have hx (i : I) : RingHom.ker (x i).toRingHom = i.asIdeal.comap π.toRingHom := by
    ext a
    change (E i).symm (Ideal.Quotient.mk i.asIdeal (π a)) = 0 ↔ π a ∈ i.asIdeal
    rw [← map_zero (E i).symm, (E i).symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hmap (i : I) : (RingHom.ker (x i).toRingHom).map π.toRingHom = i.asIdeal := by
    rw [hx]
    exact Ideal.map_comap_of_surjective π.toRingHom (Ideal.Quotient.mkₐ_surjective _ _) _
  have hinj : Function.Injective x := by
    intro i j h
    exact MaximalSpectrum.ext ((hmap i).symm.trans
      ((congrArg (fun f : S →ₐ[K] K => (RingHom.ker f.toRingHom).map π.toRingHom) h).trans
        (hmap j)))
  obtain ⟨d,hd⟩ : IsNilpotent (nilradical B) := IsArtinianRing.isNilpotent_nilradical B
  have hd' : nilradical B ^ (d+1) = ⊥ := by rw [pow_succ,hd,zero_mul]; rfl
  refine ⟨I,inferInstance,x,hinj,d+1,Nat.succ_pos _,Submodule.smul_le.mpr ?_⟩
  intro a ha p _
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change W.mkQ (a • p) = 0
  rw [W.mkQ.map_smul]
  have hpa : π a ∈ ⨅ i : I, i.asIdeal ^ (d+1) := by
    rw [Submodule.mem_iInf] at ha ⊢
    intro i
    have hm := Ideal.mem_map_of_mem π.toRingHom (ha i)
    rwa [Ideal.map_pow, hmap] at hm
  rw [← IsArtinianRing.nilradical_pow_eq_iInf, hd', Ideal.mem_bot] at hpa
  have hAnn : a ∈ U := Ideal.Quotient.eq_zero_iff_mem.mp hpa
  exact (Module.mem_annihilator.mp hAnn) (W.mkQ p)

/-- A finite affine quotient over an algebraically closed field is the exact
CRT gluing of the reductions of its model to finitely many rational support jets. -/
theorem exists_affine_support_gluing [IsAlgClosed K] (W : Submodule S Free)
    [Module.Finite K (Free ⧸ W)] :
    ∃ (I : Type) (_ : Fintype I) (x : I → S →ₐ[K] K), Function.Injective x ∧
      ∃ (d : ℕ) (_ : 0 < d), let J i := RingHom.ker (x i).toRingHom ^ d
        glueSupport J (fun i => W.map (reduceSupport (J i))) = W := by
  obtain ⟨I,_,x,hx,d,hd,hW⟩ := exists_affine_support_powers (K := K) W
  exact ⟨I,inferInstance,x,hx,d,hd,
    glueSupport_map_eq _ (pairwise_augmentation_pow x hx fun _ => d) W hW⟩

end HilbertQuarter.SmoothJets
