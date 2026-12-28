import MeshPrimaryComplement

/-! # An exact certificate for a primary block with its chosen basis -/

noncomputable section
open scoped Classical BigOperators

namespace HilbertQuarter.PrimaryCertificate
open Matrix

variable {F I C V E : Type} [Field F] [Fintype I] [Fintype C] [Fintype V]

/-- A commuting split embedding of the full joint generalized
eigenspace always has the extra polynomial identities needed for
spreading an exact primary block. -/
theorem exists_primary_certificate
    (T : I → Matrix C C F) (atPoint : I → F)
    (centered : I → Matrix V V F) (embed : Matrix C V F) (retract : Matrix V C F)
    (u : E → C → F) (hl : retract * embed = 1)
    (he : ∀ i, (T i - atPoint i • 1) * embed = embed * centered i)
    (hr : ∀ i, retract * (T i - atPoint i • 1) = centered i * retract)
    (hfull : Set.range embed.mulVec =
      {a | ∀ i, a ∈ Module.End.maxGenEigenspace (T i).toLin' (atPoint i)}) :
    ∃ B : I → Matrix C C F,
      IsPrimary T u (fun j => retract *ᵥ u j) ⟨atPoint,centered,embed,retract,B⟩ := by
  let L (i : I) := (T i - atPoint i • 1) ^ Fintype.card C
  have hjoint (z : C → F) :
      (∀ i, L i *ᵥ z = 0) ↔ z ∈ Set.range embed.mulVec := by
    rw [hfull]
    exact forall_congr' fun i => (centered_mem_maxGenEigenspace_iff T atPoint i z).symm
  obtain ⟨B,hB⟩ := exists_complementRows L (1 - embed * retract) (by
    intro z hz
    obtain ⟨x,rfl⟩ := (hjoint z).mp hz
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,hl,Matrix.mul_one,
      sub_self])
  refine ⟨B,⟨hl,he,hr,fun _ => rfl,?_,hB⟩⟩
  intro i
  have hp (d : ℕ) : (T i - atPoint i • 1) ^ d * embed = embed * centered i ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,he i,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  have hz : L i * embed = 0 := by
    ext c v
    have h := (hjoint (embed *ᵥ (Pi.single v 1))).mpr ⟨Pi.single v 1,rfl⟩ i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at h
    exact congrFun h c
  have h := congrArg (retract * ·) ((hp (Fintype.card C)).symm.trans hz)
  rwa [← Matrix.mul_assoc,hl,Matrix.one_mul,Matrix.mul_zero] at h

end HilbertQuarter.PrimaryCertificate
