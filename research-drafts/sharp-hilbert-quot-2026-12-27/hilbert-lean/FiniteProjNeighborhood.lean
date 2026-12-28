import SmoothSupportFrames
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! # One affine neighborhood for finitely many projective points -/
noncomputable section
open AlgebraicGeometry CategoryTheory Finset
namespace HilbertQuarter

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Finitely many points of a projective spectrum lie in one affine
principal chart when the infinite coefficient field has degree zero. -/
theorem proj_finite_points_affine {I : Type} [Fintype I] (x : I → Proj 𝒜)
    (hK : ∀ c : K, algebraMap K A c ∈ 𝒜 0) :
    ∃ U : (Proj 𝒜).Opens, IsAffineOpen U ∧ ∀ i, x i ∈ U := by
  classical
  let C := Proj.affineOpenCover 𝒜
  let a (i : I) := C.idx (x i)
  let deg (i : I) : ℕ := (a i).1
  let p (i : I) : A := (a i).2
  have hp (i : I) : p i ∈ 𝒜 (deg i) := (a i).2.property
  have hpos (i : I) : 0 < deg i := (a i).1.property
  have hpoint (i : I) : x i ∈ Proj.basicOpen 𝒜 (p i) := by
    rw [← Proj.opensRange_awayι 𝒜 (p i) (hp i) (hpos i)]
    exact C.covers (x i)
  let D := ∏ i, deg i
  have hD : 0 < D := Finset.prod_pos (fun i _ => hpos i)
  have hdiv (i : I) : deg i ∣ D := Finset.dvd_prod_of_mem deg (Finset.mem_univ i)
  let q (i : I) := D / deg i
  have hq (i : I) : 0 < q i := Nat.div_pos (Nat.le_of_dvd hD (hdiv i)) (hpos i)
  have hpow (i : I) : p i ^ q i ∈ 𝒜 D := by
    have h := SetLike.pow_mem_graded (q i) (hp i)
    have he : q i * deg i = D := Nat.div_mul_cancel (hdiv i)
    change p i ^ q i ∈ 𝒜 (q i * deg i) at h
    exact he ▸ h
  let V : Submodule K A :=
    { carrier := {v | v ∈ 𝒜 D}
      zero_mem' := zero_mem _
      add_mem' := add_mem
      smul_mem' := fun c v hv => by
        change v ∈ 𝒜 D at hv
        change c • v ∈ 𝒜 D
        rw [Algebra.smul_def]
        simpa only [zero_add] using SetLike.mul_mem_graded (hK c) hv }
  let W (i : I) : Submodule K V :=
    (((x i).asHomogeneousIdeal.toIdeal : Submodule A A).restrictScalars K).comap V.subtype
  have hW (i : I) : W i ≠ ⊤ := by
    intro he
    let v : V := ⟨p i ^ q i,hpow i⟩
    have hv : v ∈ W i := he.symm ▸ Submodule.mem_top
    have hh : x i ∈ Proj.basicOpen 𝒜 (p i ^ q i) := by
      rw [Proj.basicOpen_pow _ _ _ (hq i)]
      exact hpoint i
    exact (Proj.mem_basicOpen 𝒜 _ _).mp hh hv
  obtain ⟨v,hv⟩ := SmoothJets.exists_avoid_subspaces (Finset.univ : Finset I) W (fun i _ => hW i)
  refine ⟨Proj.basicOpen 𝒜 v.val,Proj.isAffineOpen_basicOpen 𝒜 _ v.property hD,?_⟩
  intro i
  exact (Proj.mem_basicOpen 𝒜 _ _).mpr (hv i (Finset.mem_univ i))

end HilbertQuarter
