import SmoothAffineLengths
import SmoothAwayJets
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Determinant

/-! # The principal-open criterion for an actual finite affine quotient -/

open scoped Classical BigOperators

namespace HilbertQuarter.SmoothJets

universe u

variable {K S : Type u} [Field K] [CommRing S] [Algebra K S] {e : ℕ}


section Unit

variable {x : S →ₐ[K] K} {n : ℕ}

/-- The image of an element in a finite pointed jet is a unit when its
value at the point is nonzero. -/
theorem isUnit_jet_of_eval_ne_zero (g : S) (h : x g ≠ 0) :
    IsUnit (Ideal.Quotient.mk (RingHom.ker x.toRingHom ^ n) g) := by
  let J := RingHom.ker x.toRingHom
  let π := Ideal.Quotient.mkₐ K (J ^ n)
  let a := algebraMap K S (x g)
  have hJ : g-a ∈ J := RingHom.mem_ker.mpr (by simp [a])
  have hnil : IsNilpotent (π (g-a)) :=
    ⟨n,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hJ n)⟩
  have ha : IsUnit (π a) := by
    rw [π.commutes (x g)]
    exact (isUnit_iff_ne_zero.mpr h).map (algebraMap K _)
  have he := hnil.isUnit_add_right_of_commute ha (Commute.all _ _)
  rwa [← map_add,sub_add_cancel] at he

end Unit

section Action

variable (W : Submodule S (Fin e → S))


/-- Multiplication in the actual affine quotient representation. -/
abbrev quotientAction : S →ₐ[K] Module.End K ((Fin e → S) ⧸ W) := Algebra.lsmul (A := S) K K ((Fin e → S) ⧸ W)

private theorem annihilator_le_action_ker :
    Module.annihilator S ((Fin e → S) ⧸ W) ≤ RingHom.ker (quotientAction (K := K) W).toRingHom := by
  intro a ha
  apply RingHom.mem_ker.mpr
  apply LinearMap.ext
  exact Module.mem_annihilator.mp ha

/-- Multiplication factors through the coordinate ring modulo the module
annihilator. -/
def faithfulQuotientAction : (S ⧸ Module.annihilator S ((Fin e → S) ⧸ W)) →ₐ[K] Module.End K ((Fin e → S) ⧸ W) :=
  Ideal.Quotient.liftₐ _ (quotientAction W) fun _ ha =>
    RingHom.mem_ker.mp (annihilator_le_action_ker (K := K) W ha)

@[simp] theorem faithfulQuotientAction_mk (a : S) :
    faithfulQuotientAction (K := K) W (Ideal.Quotient.mk _ a) = quotientAction W a := rfl

/-- Invert the denominator in the actual quotient action. -/
noncomputable def quotientAwayAction (g : S)
    (hg : IsUnit (Ideal.Quotient.mk (Module.annihilator S ((Fin e → S) ⧸ W)) g)) :
    Localization.Away g →ₐ[K] Module.End K ((Fin e → S) ⧸ W) :=
  (faithfulQuotientAction W).comp
    (awaySection g (Ideal.Quotient.mkₐ K (Module.annihilator S ((Fin e → S) ⧸ W))) hg)

@[simp] theorem quotientAwayAction_algebraMap (g : S)
    (hg : IsUnit (Ideal.Quotient.mk (Module.annihilator S ((Fin e → S) ⧸ W)) g)) (a : S) :
    quotientAwayAction (K := K) W g hg (algebraMap S (Localization.Away g) a) = quotientAction W a := by
  exact congrArg (faithfulQuotientAction (K := K) W)
    (awaySection_algebraMap g (Ideal.Quotient.mkₐ K (Module.annihilator S ((Fin e → S) ⧸ W))) hg a)

end Action

section Support

variable {I : Type u} [Fintype I] (W : Submodule S (Fin e → S))
    (x : I → S →ₐ[K] K) (len : I → ℕ)
    (N : ∀ i, Submodule (Jet (x i) (len i)) (Fin e → Jet (x i) (len i)))

private abbrev supportIdeal (i : I) : Ideal S := RingHom.ker (x i).toRingHom ^ len i

private theorem quotient_unit_of_support_ne_zero (hx : Function.Injective x)
    (hW : glueSupport (supportIdeal x len) N = W) (g : S) (hg : ∀ i, x i g ≠ 0) :
    IsUnit (Ideal.Quotient.mk (Module.annihilator S ((Fin e → S) ⧸ W)) g) := by
  let J := supportIdeal x len
  let CRT := Ideal.quotientInfRingEquivPiQuotient J (pairwise_augmentation_pow x hx len)
  let u (i : I) : (S ⧸ J i)ˣ := (isUnit_jet_of_eval_ne_zero (n := len i) g (hg i)).unit
  let t (i : I) : S ⧸ J i := ((u i)⁻¹ : (S ⧸ J i)ˣ)
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (CRT.symm t)
  have ha' (i : I) : Ideal.Quotient.mk (J i) a = t i :=
    (Ideal.quotientInfRingEquivPiQuotient_mk_apply (pairwise_augmentation_pow x hx len) a i).symm.trans
      (congrFun ((congrArg CRT ha).trans (CRT.apply_symm_apply _)) i)
  have hann : g*a-1 ∈ Module.annihilator S ((Fin e → S) ⧸ W) := by
    apply Module.mem_annihilator.mpr
    intro z
    obtain ⟨z,rfl⟩ := W.mkQ_surjective z
    change W.mkQ ((g*a-1) • z) = 0
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    rw [← hW,mem_glueSupport]
    intro i
    have hzero : Ideal.Quotient.mk (J i) (g*a-1) = 0 := by
      rw [map_sub,map_mul,map_one,ha',sub_eq_zero]
      have hu : (u i : S ⧸ J i) = Ideal.Quotient.mk (J i) g := IsUnit.unit_spec _
      rw [← hu]
      exact Units.mul_inv _
    rw [LinearMap.map_smulₛₗ,hzero,zero_smul]
    exact (N i).zero_mem
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ a) ?_
  rw [← map_mul,← sub_eq_zero,← map_one (Ideal.Quotient.mk _),← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hann

omit [Fintype I] in
private theorem support_ne_zero_of_action_unit
    (hW : glueSupport (supportIdeal x len) N = W)
    (hpos : ∀ i, 0 < Module.finrank K ((Fin e → Jet (x i) (len i)) ⧸ N i))
    (g : S) (hg : IsUnit (quotientAction (K := K) W g)) :
    ∀ i, x i g ≠ 0 := by
  intro i hz
  let J := supportIdeal x len i
  let Q := (Fin e → S ⧸ J) ⧸ N i
  have hnon : Nontrivial Q := Module.nontrivial_of_finrank_pos (hpos i)
  let : Nontrivial Q := hnon
  obtain ⟨b,hb⟩ := exists_ne (0 : Q)
  obtain ⟨q,hq⟩ := (N i).mkQ_surjective b
  choose p hp using fun j : Fin e => Ideal.Quotient.mk_surjective (q j)
  have hpq : reduceSupport J p = q := funext hp
  have hs := (Module.End.isUnit_iff _).mp (hg.pow (len i))
  obtain ⟨a,ha⟩ := hs.surjective (W.mkQ p)
  obtain ⟨a,rfl⟩ := W.mkQ_surjective a
  have he : W.mkQ ((g^len i) • a - p) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    rw [← map_pow] at ha
    exact ha
  have hm : reduceSupport J ((g^len i) • a - p) ∈ N i :=
    (mem_glueSupport.mp (hW.symm ▸ (Submodule.Quotient.mk_eq_zero W).mp he)) i
  have hg0 : Ideal.Quotient.mk J (g ^ len i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (RingHom.mem_ker.mpr hz) (len i))
  rw [map_sub,LinearMap.map_smulₛₗ,hg0,zero_smul,zero_sub,hpq] at hm
  exact hb (hq.symm.trans ((Submodule.Quotient.mk_eq_zero (N i)).mpr ((N i).neg_mem_iff.mp hm)))

/-- Multiplication by a denominator is invertible exactly when it does
not vanish at any nonzero support component of the marked quotient. -/
theorem quotientAction_isUnit_iff_support (hx : Function.Injective x)
    (hW : glueSupport (supportIdeal x len) N = W)
    (hpos : ∀ i, 0 < Module.finrank K ((Fin e → Jet (x i) (len i)) ⧸ N i)) (g : S) :
    IsUnit (quotientAction (K := K) W g) ↔ ∀ i, x i g ≠ 0 :=
  ⟨support_ne_zero_of_action_unit W x len N hW hpos g,fun h =>
    (quotient_unit_of_support_ne_zero W x len N hx hW g h).map (faithfulQuotientAction W)⟩

/-- For a principal open containing the support, the localized coordinate
algebra acts on the original quotient and extends its specified action. -/
noncomputable def markedQuotientAwayAction (hx : Function.Injective x)
    (hW : glueSupport (supportIdeal x len) N = W) (g : S) (hg : ∀ i, x i g ≠ 0) :
    Localization.Away g →ₐ[K] Module.End K ((Fin e → S) ⧸ W) :=
  quotientAwayAction W g (quotient_unit_of_support_ne_zero W x len N hx hW g hg)

@[simp] theorem markedQuotientAwayAction_algebraMap (hx : Function.Injective x)
    (hW : glueSupport (supportIdeal x len) N = W) (g : S) (hg : ∀ i, x i g ≠ 0) (a : S) :
    markedQuotientAwayAction W x len N hx hW g hg (algebraMap S (Localization.Away g) a) =
      quotientAction W a :=
  quotientAwayAction_algebraMap W g _ a

/-- The determinant condition cutting out the principal-open quotient locus
is equivalent to the marked support condition. -/
theorem quotientAction_det_ne_zero_iff_support
    [Module.Finite K ((Fin e → S) ⧸ W)] (hx : Function.Injective x)
    (hW : glueSupport (supportIdeal x len) N = W)
    (hpos : ∀ i, 0 < Module.finrank K ((Fin e → Jet (x i) (len i)) ⧸ N i)) (g : S) :
    (quotientAction (K := K) W g).det ≠ 0 ↔ ∀ i, x i g ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
  exact quotientAction_isUnit_iff_support W x len N hx hW hpos g

end Support

/-- Every finite affine quotient over an algebraically closed field has
exact marked support data, with the principal-open condition detected by
the determinant of multiplication in the original quotient. -/
theorem affine_support_exact_open {K S : Type} [Field K] [CommRing S] [Algebra K S]
    [IsAlgClosed K] (W : Submodule S (Fin e → S))
    [Module.Finite K ((Fin e → S) ⧸ W)] :
    ∃ (I : Type) (_ : Fintype I) (x : I → S →ₐ[K] K) (len : I → ℕ),
      Function.Injective x ∧ (∀ i, 0 < len i) ∧
      (∑ i, len i) = Module.finrank K ((Fin e → S) ⧸ W) ∧
      ∃ N : ∀ i, Submodule (Jet (x i) (len i)) (Fin e → Jet (x i) (len i)),
        (∀ i, Module.Finite K ((Fin e → Jet (x i) (len i)) ⧸ N i) ∧
          Module.finrank K ((Fin e → Jet (x i) (len i)) ⧸ N i) = len i) ∧
        glueSupport (fun i => RingHom.ker (x i).toRingHom ^ len i) N = W ∧
          ∀ g : S, (quotientAction (K := K) W g).det ≠ 0 ↔ ∀ i, x i g ≠ 0 := by
  obtain ⟨I,_,x,len,hx,hpos,hlen,N,hN,hW⟩ := affine_support_exact (K := K) W
  refine ⟨I,inferInstance,x,len,hx,hpos,hlen,N,hN,hW,?_⟩
  exact quotientAction_det_ne_zero_iff_support W x len N hx hW (fun i => (hpos i).trans_eq (hN i).2.symm)

end HilbertQuarter.SmoothJets
