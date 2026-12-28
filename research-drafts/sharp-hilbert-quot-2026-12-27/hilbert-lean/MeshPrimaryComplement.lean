import MeshPrimaryCertificateSpread

/-! # Completeness of the primary matrix certificate -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.PrimaryCertificate

open Matrix Module

variable {F I C V E : Type} [Field F] [Fintype I] [Fintype C] [Fintype V]

/-- A matrix vanishing on the joint kernel of finitely many matrices
factors through their stacked rows. -/
theorem exists_complementRows (L : I → Matrix C C F) (P : Matrix C C F)
    (h : ∀ z : C → F, (∀ i, L i *ᵥ z = 0) → P *ᵥ z = 0) :
    ∃ B : I → Matrix C C F, ∑ i, B i * L i = P := by
  let H : (C → F) →ₗ[F] I → C → F := LinearMap.pi (fun i => (L i).toLin')
  have hker : LinearMap.ker H ≤ LinearMap.ker P.toLin' := by
    intro x hx
    apply h x
    exact fun i => congrFun (LinearMap.mem_ker.mp hx) i
  let Q := (LinearMap.ker H).liftQ P.toLin' hker
  let q := Q.comp H.quotKerEquivRange.symm.toLinearMap
  obtain ⟨R,hR⟩ := (LinearMap.range H).subtype.exists_leftInverse_of_injective
    (LinearMap.range H).ker_subtype
  let r := q.comp R
  have hr (a : C → F) : r (H a) = P.toLin' a := by
    let b : LinearMap.range H := ⟨H a,⟨a,rfl⟩⟩
    have hb : R (H a) = b := LinearMap.congr_fun hR b
    change Q (H.quotKerEquivRange.symm (R (H a))) = _
    rw [hb]
    have he := H.quotKerEquivRange_symm_apply_image a b.property
    rw [he]
    rfl
  let B (i : I) := (r.comp (LinearMap.single F (fun _ : I => C → F) i)).toMatrix'
  refine ⟨B,Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro a
  rw [map_sum]
  simp only [LinearMap.sum_apply,toLin'_mul,B,toLin'_toMatrix',LinearMap.comp_apply,LinearMap.single_apply]
  change (∑ i, r (Pi.single i (H a i))) = _
  rw [← map_sum,LinearMap.sum_single_apply,hr]

omit [Fintype I] [Fintype V] in
/-- The ambient-dimension power detects the whole primary generalized
eigenspace in each coordinate. -/
theorem centered_mem_maxGenEigenspace_iff (T : I → Matrix C C F) (p : I → F)
    (i : I) (a : C → F) :
    a ∈ Module.End.maxGenEigenspace (T i).toLin' (p i) ↔
      ((T i - p i • 1) ^ Fintype.card C) *ᵥ a = 0 := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,Module.finrank_fintype_fun_eq_card,
    Module.End.mem_genEigenspace_nat,LinearMap.mem_ker]
  rw [← Matrix.toLin'_apply,Matrix.toLin'_pow,map_sub,map_smul,Matrix.toLin'_one]
  rfl

/-- The exact matrix certificate identifies the full geometric primary
block, and the specified projection lands in the recorded block. -/
theorem IsPrimary.range_eq_generalized (T : I → Matrix C C F) (u : E → C → F) (v : E → V → F)
    (D : Split I C V F) (h : IsPrimary T u v D) :
    Set.range D.embed.mulVec = {a | ∀ i, a ∈ Module.End.maxGenEigenspace (T i).toLin' (D.atPoint i)} := by
  rw [h.range_eq T u v D]
  ext a
  simp only [Set.mem_ofPred_eq,centeredAmbient,centered_mem_maxGenEigenspace_iff]

end HilbertQuarter.PrimaryCertificate
