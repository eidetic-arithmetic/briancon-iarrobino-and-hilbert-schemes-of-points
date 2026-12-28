import SmoothRelativeJets
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Spectrum.Maximal.Basic

open scoped BigOperators

namespace HilbertQuarter.SmoothJets

variable {K S : Type*} [Field K] [CommRing S] [Algebra K S]

/-- Distinct rational points have distinct augmentation ideals. -/
theorem augmentation_ker_injective :
    Function.Injective (fun x : S →ₐ[K] K => RingHom.ker x.toRingHom) := by
  intro x y h
  ext a
  have ha : a - algebraMap K S (x a) ∈ RingHom.ker x.toRingHom :=
    RingHom.mem_ker.mpr (by change x _ = 0; simp)
  change RingHom.ker x.toRingHom = RingHom.ker y.toRingHom at h
  rw [h] at ha
  have he : y (a - algebraMap K S (x a)) = 0 := RingHom.mem_ker.mp ha
  exact (sub_eq_zero.mp (by simpa using he)).symm

/-- Arbitrary powers of distinct rational-point augmentation ideals are pairwise coprime. -/
theorem pairwise_augmentation_pow {I : Type*} (x : I → (S →ₐ[K] K))
    (hx : Function.Injective x) (q : I → ℕ) :
    Pairwise (fun i j => IsCoprime (RingHom.ker (x i).toRingHom ^ q i)
      (RingHom.ker (x j).toRingHom ^ q j)) := by
  intro i j hij
  let m (i : I) : MaximalSpectrum S := ⟨RingHom.ker (x i).toRingHom,
    RingHom.ker_isMaximal_of_surjective (x i).toRingHom
      (fun a => ⟨_,(x i).commutes a⟩)⟩
  have hne : m i ≠ m j := fun h =>
    hij (hx (augmentation_ker_injective (congrArg MaximalSpectrum.asIdeal h)))
  exact (MaximalSpectrum.isCoprime_of_ne hne).pow

section Gluing

variable {I : Type*} {e : ℕ}

local notation "Free" => (Fin e → S)

/-- Reduce the coordinates of a free module modulo an ideal. -/
def reduceSupport (J : Ideal S) : Free →ₛₗ[Ideal.Quotient.mk J] (Fin e → S ⧸ J) where
  toFun v j := Ideal.Quotient.mk J (v j)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

/-- The reduction is also linear over the coefficient field. -/
def reduceSupportLinear (J : Ideal S) : Free →ₗ[K] (Fin e → S ⧸ J) where
  toFun := reduceSupport J
  map_add' := (reduceSupport J).map_add
  map_smul' a p := by
    ext j
    exact (Ideal.Quotient.mkₐ K J).toLinearMap.map_smul a (p j)

/-- An ambient kernel reconstructed from the local kernels of its support components. -/
def glueSupport (J : I → Ideal S) (N : ∀ i, Submodule (S ⧸ J i) (Fin e → S ⧸ J i)) :
    Submodule S Free :=
  ⨅ i, (N i).comap (reduceSupport (J i))

@[simp] theorem mem_glueSupport {J : I → Ideal S}
    {N : ∀ i, Submodule (S ⧸ J i) (Fin e → S ⧸ J i)} {v : Free} :
    v ∈ glueSupport J N ↔ ∀ i, reduceSupport (J i) v ∈ N i := by
  rw [glueSupport, Submodule.mem_iInf]
  rfl

variable [Fintype I]

theorem reduction_surjective (J : I → Ideal S) (hJ : Pairwise (fun i j => IsCoprime (J i) (J j))) :
    Function.Surjective (fun p : Free => fun i => reduceSupport (J i) p) := by
  intro v
  let E := Ideal.quotientInfRingEquivPiQuotient J hJ
  choose f hf using fun j : Fin e =>
    Ideal.Quotient.mk_surjective (E.symm (fun i => v i j))
  refine ⟨f, ?_⟩
  funext i j
  exact (Ideal.quotientInfRingEquivPiQuotient_mk_apply hJ (f j) i).symm.trans
    (congrFun ((congrArg E (hf j)).trans (E.apply_symm_apply _)) i)

theorem map_glueSupport (J : I → Ideal S) (hJ : Pairwise (fun i j => IsCoprime (J i) (J j)))
    (N : ∀ i, Submodule (S ⧸ J i) (Fin e → S ⧸ J i)) (i : I) :
    (glueSupport J N).map (reduceSupport (J i)) = N i := by
  classical
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (iInf_le _ i)) ?_
  intro v hv
  let w (j : I) : Fin e → S ⧸ J j := if h : j = i then h.symm ▸ v else 0
  obtain ⟨p,hp⟩ := reduction_surjective (e := e) J hJ w
  have hpn : p ∈ glueSupport J N := mem_glueSupport.mpr (by
    intro j
    have hp' : reduceSupport (J j) p = w j := congrFun hp j
    rw [hp']
    by_cases hj : j = i
    · subst j
      simpa [w] using hv
    · simp [w,hj])
  exact ⟨p,hpn,by simpa [w] using congrFun hp i⟩

/-- The colored support pieces have exactly their direct product as the ambient quotient. -/
noncomputable def glueSupportQuotientEquiv (J : I → Ideal S) (hJ : Pairwise (fun i j => IsCoprime (J i) (J j)))
    (N : ∀ i, Submodule (S ⧸ J i) (Fin e → S ⧸ J i)) :
    (Free ⧸ glueSupport J N) ≃ₗ[K] (∀ i, ((Fin e → S ⧸ J i) ⧸ N i)) := by
  let q := LinearMap.pi (fun i => ((N i).mkQ.restrictScalars K).comp (reduceSupportLinear (J i)))
  have hq : Function.Surjective q := by
    intro x
    choose v hv using fun i => (N i).mkQ_surjective (x i)
    obtain ⟨p,hp⟩ := reduction_surjective J hJ v
    refine ⟨p, funext fun i => ?_⟩
    change (N i).mkQ (reduceSupport (J i) p) = x i
    have hp' : reduceSupport (J i) p = v i := congrFun hp i
    rw [hp', hv i]
  have hk : (glueSupport J N).restrictScalars K = LinearMap.ker q := by
    ext p
    rw [Submodule.restrictScalars_mem, mem_glueSupport, LinearMap.mem_ker]
    exact ⟨fun hp => funext fun i => (Submodule.Quotient.mk_eq_zero (N i)).mpr (hp i),
      fun hp i => (Submodule.Quotient.mk_eq_zero (N i)).mp (congrFun hp i)⟩
  exact ((Submodule.Quotient.restrictScalarsEquiv K _).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans (q.quotKerEquivOfSurjective hq)

/-- The length of the glued quotient is the sum of its local lengths. -/
theorem finrank_glueSupport (J : I → Ideal S) (hJ : Pairwise (fun i j => IsCoprime (J i) (J j)))
    (N : ∀ i, Submodule (S ⧸ J i) (Fin e → S ⧸ J i))
    [∀ i, Module.Finite K ((Fin e → S ⧸ J i) ⧸ N i)] :
    Module.finrank K (Free ⧸ glueSupport J N) =
      ∑ i, Module.finrank K ((Fin e → S ⧸ J i) ⧸ N i) :=
  (glueSupportQuotientEquiv (K := K) J hJ N).finrank_eq.trans (Module.finrank_pi_fintype _)

/-- The kernel of coordinate reduction is the ideal times the free module. -/
theorem ker_reduceSupport (J : Ideal S) :
    LinearMap.ker (reduceSupport (e := e) J) = J • (⊤ : Submodule S Free) := by
  apply le_antisymm
  · intro p hp
    have he : (∑ j, p j • Pi.basisFun S (Fin e) j) = p :=
      (Pi.basisFun S (Fin e)).sum_repr p
    rw [← he]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ trivial
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp hp) j)
  · apply Submodule.smul_le.mpr
    intro a ha p _
    rw [LinearMap.mem_ker, LinearMap.map_smulₛₗ, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_smul (S ⧸ J) (reduceSupport J p)

/-- Every ambient kernel killed by the intersection of the support ideals is
reconstructed from its local images by the same Chinese remainder gluing. -/
theorem glueSupport_map_eq (J : I → Ideal S) (hJ : Pairwise (fun i j => IsCoprime (J i) (J j)))
    (W : Submodule S Free) (hW : (⨅ i, J i) • (⊤ : Submodule S Free) ≤ W) :
    glueSupport J (fun i => W.map (reduceSupport (J i))) = W := by
  classical
  apply le_antisymm
  · intro v hv
    choose p hp hpv using mem_glueSupport.mp hv
    let w (i j : I) : S ⧸ J j := if i = j then 1 else 0
    let E := Ideal.quotientInfRingEquivPiQuotient J hJ
    choose t ht using fun i =>
      Ideal.Quotient.mk_surjective (E.symm (w i))
    have ht' (i j : I) : Ideal.Quotient.mk (J j) (t i) = w i j :=
      (Ideal.quotientInfRingEquivPiQuotient_mk_apply hJ (t i) j).symm.trans
        (congrFun ((congrArg E (ht i)).trans (E.apply_symm_apply _)) j)
    let u : Free := ∑ i, t i • p i
    have hu : u ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hp i)
    have heu (j : I) : reduceSupport (J j) u = reduceSupport (J j) v := by
      rw [show u = _ from rfl, map_sum, Finset.sum_eq_single j]
      · rw [LinearMap.map_smulₛₗ, ht', show w j j = 1 from ite_eq_left rfl, one_smul, hpv]
      · intro i _ hij
        rw [LinearMap.map_smulₛₗ, ht', show w i j = 0 from ite_eq_right hij]
        exact zero_smul (S ⧸ J j) (reduceSupport (J j) (p i))
      · simp
    have hd : v-u ∈ LinearMap.ker (reduceSupport (⨅ i, J i)) := by
      rw [LinearMap.mem_ker]
      funext j
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Submodule.mem_iInf]
      intro i
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change reduceSupport (J i) (v-u) j = 0
      rw [map_sub, heu, sub_self]
      rfl
    rw [ker_reduceSupport] at hd
    simpa using W.add_mem (hW hd) hu
  · exact le_iInf (fun i => Submodule.le_comap_map _ _)

end Gluing

end HilbertQuarter.SmoothJets
