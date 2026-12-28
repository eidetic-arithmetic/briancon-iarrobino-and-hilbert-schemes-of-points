import SmoothAffineSupport
import SmoothSupportCutoff

open scoped BigOperators

namespace HilbertQuarter.SmoothJets

variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {e : ℕ}

local notation "Free" => (Fin e → S)

private theorem reduceSupport_one_surj (J : Ideal S) :
    Function.Surjective (reduceSupport (e := e) J) := by
  intro v
  choose f hf using fun j => Ideal.Quotient.mk_surjective (v j)
  exact ⟨f,funext hf⟩

/-- The local quotient over the truncated algebra equals the quotient by its
inverse image in the ambient free module. -/
noncomputable def supportQuotientEquiv (J : Ideal S)
    (N : Submodule (S ⧸ J) (Fin e → S ⧸ J)) :
    (Free ⧸ N.comap (reduceSupport J)) ≃ₗ[K] ((Fin e → S ⧸ J) ⧸ N) := by
  let q := (N.mkQ.restrictScalars K).comp (reduceSupportLinear J)
  have hq : Function.Surjective q := N.mkQ_surjective.comp (reduceSupport_one_surj J)
  have hk : (N.comap (reduceSupport J)).restrictScalars K = LinearMap.ker q := by
    ext p
    change reduceSupport J p ∈ N ↔ N.mkQ (reduceSupport J p) = 0
    exact (Submodule.Quotient.mk_eq_zero N).symm
  exact ((Submodule.Quotient.restrictScalarsEquiv K _).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans (q.quotKerEquivOfSurjective hq)

private theorem smul_quotient_eq_bot_iff (J : Ideal S) (N : Submodule S Free) :
    J • (⊤ : Submodule S (Free ⧸ N)) = ⊥ ↔ J • (⊤ : Submodule S Free) ≤ N := by
  have hq : (⊤ : Submodule S Free).map N.mkQ = ⊤ :=
    by rw [Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective]
  rw [← hq, ← Submodule.map_smul'', ← le_bot_iff, Submodule.map_le_iff_le_comap,
    ← LinearMap.ker, Submodule.ker_mkQ]

/-- Each ambient support component can be cut off at its own quotient length. -/
theorem support_component_cutoff (J : Ideal S) (N : Submodule S Free)
    [Module.Finite K (Free ⧸ N)]
    (h : ∃ d, J ^ d • (⊤ : Submodule S Free) ≤ N) :
    J ^ Module.finrank K (Free ⧸ N) • (⊤ : Submodule S Free) ≤ N := by
  apply (smul_quotient_eq_bot_iff _ _).mp
  apply ideal_smul_finrank_eq_bot
  obtain ⟨d,hd⟩ := h
  exact ⟨d,(smul_quotient_eq_bot_iff _ _).mpr hd⟩

/-- Every finite affine quotient over an algebraically closed field is obtained
by gluing punctual quotients at distinct rational points, with exact lengths
and with each local augmentation ideal truncated at the corresponding length. -/
theorem affine_support_exact [IsAlgClosed K] (W : Submodule S Free)
    [Module.Finite K (Free ⧸ W)] :
    ∃ (I : Type) (_ : Fintype I) (x : I → S →ₐ[K] K) (len : I → ℕ),
      Function.Injective x ∧ (∀ i, 0 < len i) ∧
      (∑ i, len i) = Module.finrank K (Free ⧸ W) ∧
      ∃ (N : ∀ i, Submodule (Jet (x i) (len i)) (Fin e → Jet (x i) (len i))),
        (∀ i, Module.Finite K ((Fin e → Jet (x i) (len i)) ⧸ N i) ∧
          Module.finrank K ((Fin e → Jet (x i) (len i)) ⧸ N i) = len i) ∧
        glueSupport (fun i => RingHom.ker (x i).toRingHom ^ len i) N = W := by
  classical
  obtain ⟨I,_,x,hx,d,hd,hg⟩ := exists_affine_support_gluing (K := K) W
  let J (i : I) := RingHom.ker (x i).toRingHom
  let N (i : I) := W.map (reduceSupport (J i ^ d))
  let Wloc (i : I) := (N i).comap (reduceSupport (J i ^ d))
  let A (i : I) := (Fin e → S ⧸ J i ^ d) ⧸ N i
  let V (i : I) := Free ⧸ Wloc i
  let Q : (Free ⧸ W) ≃ₗ[K] (∀ i, A i) :=
    (Submodule.quotEquivOfEq _ _ hg.symm).restrictScalars K |>.trans
      (glueSupportQuotientEquiv (K := K) (fun i => J i ^ d)
        (pairwise_augmentation_pow x hx fun _ => d) N)
  let : Module.Finite K (∀ i, A i) := Module.Finite.equiv Q
  let : ∀ i, Module.Finite K (A i) := fun i =>
    Module.Finite.of_surjective (LinearMap.proj i) (LinearMap.proj_surjective i)
  let E (i : I) : V i ≃ₗ[K] A i := supportQuotientEquiv (J i ^ d) (N i)
  let : ∀ i, Module.Finite K (V i) := fun i => Module.Finite.equiv (E i).symm
  let len (i : I) := Module.finrank K (V i)
  have hsum : Module.finrank K (Free ⧸ W) = ∑ i, len i := by
    rw [Q.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => (E i).finrank_eq.symm
  have hpower (i : I) : J i ^ len i • (⊤ : Submodule S Free) ≤ Wloc i := by
    apply support_component_cutoff (K := K)
    refine ⟨d,?_⟩
    rw [← ker_reduceSupport]
    intro v hv
    change reduceSupport (J i ^ d) v ∈ N i
    rw [LinearMap.mem_ker.mp hv]
    exact (N i).zero_mem
  let I' := {i : I // 0 < len i}
  let : Fintype I' := Fintype.ofFinite _
  let J' (i : I') := J i.val ^ len i.val
  let N' (i : I') := (Wloc i.val).map (reduceSupport (J' i))
  have hcomap (i : I') : (N' i).comap (reduceSupport (J' i)) = Wloc i.val := by
    apply Submodule.comap_map_eq_self
    rw [ker_reduceSupport]
    exact hpower i.val
  refine ⟨I',inferInstance,fun i => x i.val,fun i => len i.val,
    hx.comp Subtype.val_injective,fun i => i.property,?_,N',?_,?_⟩
  · rw [hsum]
    have hfilter : (∑ i : I', len i.val) = ∑ i ∈ (Finset.univ.filter fun i => 0 < len i), len i := by
      exact (Finset.sum_subtype _ (fun i => by simp) _).symm
    rw [hfilter]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro i _ hi
      simpa using hi)
  · intro i
    let P := (Submodule.quotEquivOfEq _ _ (hcomap i).symm).restrictScalars K |>.trans
      (supportQuotientEquiv (K := K) (J' i) (N' i))
    exact ⟨Module.Finite.equiv P,P.finrank_eq.symm⟩
  · rw [← hg]
    ext v
    rw [mem_glueSupport, mem_glueSupport]
    constructor
    · intro h i
      by_cases hi : 0 < len i
      · exact (hcomap ⟨i,hi⟩).le (h ⟨i,hi⟩)
      · have hz : len i = 0 := Nat.eq_zero_of_not_pos hi
        let : Subsingleton (V i) := (Module.finrank_eq_zero_iff_of_free K (V i)).mp hz
        exact (Submodule.Quotient.mk_eq_zero (Wloc i)).mp (Subsingleton.elim _ _)
    · intro h i
      exact (hcomap i).ge (h i.val)

end HilbertQuarter.SmoothJets
