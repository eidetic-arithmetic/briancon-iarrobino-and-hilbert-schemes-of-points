import MeshPrimaryCertificateSpread
import Mathlib.Algebra.Module.TransferInstance

/-! # The ambient action on a recorded primary block -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.PrimaryCertificate
open Matrix MvPolynomial

variable {F S I C V E : Type} [Field F] [CommRing S] [Algebra F S]
  [Fintype I] [Fintype C] [Fintype V] [Module S (C → F)]
  [IsScalarTower F S (C → F)]

/-- A full primary split of the ambient coordinate operators inherits
the actual presented-algebra action, with the recorded matrices acting
by the shifted elements of the ambient algebra. -/
theorem IsPrimary.inherits_ambient_action (D : Split I C V F)
    (T : I → Matrix C C F) (u : E → C → F) (v : E → V → F)
    (h : IsPrimary T u v D)
    (q : MvPolynomial I F →ₐ[F] S) (hq : Function.Surjective q)
    (hqT : ∀ i z, (T i) *ᵥ z = q (X i) • z) :
    ∃ mS : Module S (V → F),
      letI := mS
      IsScalarTower F S (V → F) ∧
        ∀ i z, D.centered i *ᵥ z = (q (X i) - algebraMap F S (D.atPoint i)) • z := by
  let L := D.embed.toLin'
  let P := LinearMap.range L
  have hL : Function.Injective L := by
    apply (show Function.LeftInverse D.retract.toLin' L from ?_).injective
    intro z
    change D.retract *ᵥ (D.embed *ᵥ z) = z
    rw [Matrix.mulVec_mulVec,h.retraction,Matrix.one_mulVec]
  have hl (i : I) (z : V → F) :
      L (D.centered i *ᵥ z) = (q (X i) - algebraMap F S (D.atPoint i)) • L z := by
    change D.embed *ᵥ (D.centered i *ᵥ z) = _
    rw [Matrix.mulVec_mulVec, ← h.embed_action i, ← Matrix.mulVec_mulVec]
    change (T i - D.atPoint i • 1) *ᵥ (D.embed *ᵥ z) = _
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hqT,sub_smul,algebraMap_smul]
    rfl
  have hX (i : I) (z : C → F) (hz : z ∈ P) : q (X i) • z ∈ P := by
    obtain ⟨w,rfl⟩ := hz
    have hp : (q (X i) - algebraMap F S (D.atPoint i)) • L w ∈ P :=
      hl i w ▸ ⟨_,rfl⟩
    have he := P.add_mem hp (P.smul_mem (D.atPoint i) ⟨w,rfl⟩)
    rwa [sub_smul,algebraMap_smul,sub_add_cancel] at he
  have hP (s : S) (z : C → F) (hz : z ∈ P) : s • z ∈ P := by
    obtain ⟨p,rfl⟩ := hq s
    induction p using MvPolynomial.induction_on generalizing z with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,algebraMap_smul]
      exact P.smul_mem a hz
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add,add_smul]
      exact P.add_mem (h₁ z hz) (h₂ z hz)
    | mul_X p i hp =>
      rw [map_mul,mul_smul]
      exact hp _ (hX i z hz)
  let W : Submodule S (C → F) := {
    carrier := P
    add_mem' := P.add_mem
    zero_mem' := P.zero_mem
    smul_mem' := hP }
  let G : (V → F) ≃ₗ[F] W := LinearEquiv.ofBijective
    (L.codRestrict (W.restrictScalars F) (fun z => ⟨z,rfl⟩))
    ⟨fun z z' hz => hL (congrArg Subtype.val hz),fun z => by
      obtain ⟨w,hw⟩ := z.property
      exact ⟨w,Subtype.ext hw⟩⟩
  let _ := G.toAddEquiv.module S
  refine ⟨‹Module S (V → F)›,G.isScalarTower S,?_⟩
  intro i z
  let H := G.toAddEquiv.linearEquiv S
  apply H.injective
  rw [map_smul]
  apply Subtype.ext
  exact hl i z

section MarkedPoint

variable [Nonempty V] [Module S (V → F)] [IsScalarTower F S (V → F)]

omit [Module S (C → F)] [IsScalarTower F S (C → F)] in
/-- The marked coordinate values of a nonzero split block define an
actual point of the presented algebra. This uses the nilpotence on the
block and holds over the field in which the point is marked. -/
theorem IsPrimary.marked_ambient_point (D : Split I C V F)
    (T : I → Matrix C C F) (u : E → C → F) (v : E → V → F) (h : IsPrimary T u v D)
    (q : MvPolynomial I F →ₐ[F] S) (hq : Function.Surjective q)
    (ha : ∀ i z, D.centered i *ᵥ z = (q (X i) - algebraMap F S (D.atPoint i)) • z) :
    ∃ p : S →ₐ[F] F, ∀ i, p (q (X i)) = D.atPoint i := by
  let a (i : I) := q (X i) - algebraMap F S (D.atPoint i)
  have hp (i : I) (k : ℕ) (z : V → F) :
      D.centered i ^ k *ᵥ z = a i ^ k • z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',← Matrix.mulVec_mulVec,ih,ha,mul_smul]
  have hn (i : I) (z : V → F) : a i ^ Fintype.card C • z = 0 := by
    rw [← hp,h.nilpotent,Matrix.zero_mulVec]
  have hcommon (B : Finset I) : ∃ z : V → F, z ≠ 0 ∧ ∀ i ∈ B, a i • z = 0 := by
    induction B using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 1,fun h => one_ne_zero (congrFun h (Classical.choice ‹Nonempty V›)),by simp⟩
    | insert i B _ ih =>
      obtain ⟨z,hz,hB⟩ := ih
      have hpow : ∃ k : ℕ, a i ^ k • z = 0 := ⟨Fintype.card C,hn i z⟩
      let k := Nat.find hpow
      have hk : 0 < k := by
        by_contra! h'
        have he : a i ^ k • z = 0 := Nat.find_spec hpow
        rw [Nat.eq_zero_of_le_zero h',pow_zero,one_smul] at he
        exact hz he
      have hk' : k-1+1 = k := by omega
      refine ⟨a i ^ (k-1) • z,Nat.find_min hpow (by omega),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← mul_smul,← pow_succ',hk']
        exact Nat.find_spec hpow
      · rw [smul_comm (a j), hB j hj, smul_zero]
  obtain ⟨z,hz,hz'⟩ := hcommon Finset.univ
  have hgen (i : I) : q (X i) • z = D.atPoint i • z := by
    have h := hz' i (Finset.mem_univ i)
    change (q (X i) - algebraMap F S (D.atPoint i)) • z = 0 at h
    rwa [sub_smul,algebraMap_smul,sub_eq_zero] at h
  let t : MvPolynomial I F →ₐ[F] F := aeval D.atPoint
  have ht (b : MvPolynomial I F) : q b • z = t b • z := by
    induction b using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, q.commutes, t.commutes, algebraMap_smul]
      rfl
    | add b₁ b₂ h₁ h₂ => rw [map_add,map_add,add_smul,add_smul,h₁,h₂]
    | mul_X b i hb =>
      rw [map_mul,map_mul,mul_smul,mul_smul,hgen,smul_comm (q b),hb,
        show t (X i) = D.atPoint i from MvPolynomial.aeval_X _ _,smul_comm (D.atPoint i) (t b)]
  have hker : RingHom.ker q.toRingHom ≤ RingHom.ker t.toRingHom := by
    intro b hb
    have he : q b = 0 := RingHom.mem_ker.mp hb
    have htz := ht b
    rw [he,zero_smul,eq_comm] at htz
    exact RingHom.mem_ker.mpr ((smul_eq_zero.mp htz).resolve_right hz)
  exact ⟨AlgHom.liftOfSurjective q hq t hker,fun i => by
    rw [AlgHom.liftOfSurjective_apply]
    exact MvPolynomial.aeval_X _ _⟩

end MarkedPoint

end HilbertQuarter.PrimaryCertificate
