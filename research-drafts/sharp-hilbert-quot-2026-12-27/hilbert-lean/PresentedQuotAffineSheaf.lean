import PresentedQuotAffineEquivalence
import PresentedQuotientSheaf
import AffineSheafFiniteSupport
import SmoothFrameNaturality
import Mathlib.RingTheory.FiniteType

/-! # Quasi-coherent quotient families over affine test schemes -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000

namespace HilbertQuarter.QuotScheme

open AffineSheafQuotient Monomial PolyModule QuotFunctor SmoothJets

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {m e n : ℕ}
    (J : Ideal (Pol K m))

local notation "𝑆" => A ⊗[K] (Pol K m ⧸ J)
local notation "𝑀" => ModuleCat.of (CommRingCat.of 𝑆) (Fin e → 𝑆)
local notation "𝑰" => SmoothJets.presentedIdeal (A := A) J

local instance ambientSemiring : Semiring 𝑆 :=
  (show CommRing 𝑆 from inferInstance).toRing.toSemiring

local instance ambientAddCommMonoid : AddCommMonoid 𝑆 :=
  (show AddCommGroup 𝑆 from inferInstance).toAddCommMonoid

local instance ambientFreeAddCommMonoid : AddCommMonoid (Fin e → 𝑆) :=
  (show AddCommGroup (Fin e → 𝑆) from inferInstance).toAddCommMonoid

/-- The polynomial presentation of the base-changed ambient affine algebra. -/
def presentedPolynomialToTensor : Pol A m →ₐ[A] 𝑆 :=
  (presentedBaseChange (A := A) J).symm.toAlgHom.comp (Ideal.Quotient.mkₐ A 𝑰)

private theorem reduction_surj :
    Function.Surjective (presentedPolynomialToTensor (A := A) J) :=
  (presentedBaseChange (A := A) J).symm.surjective.comp Ideal.Quotient.mk_surjective

private instance reductionRingSurjective :
    RingHomSurjective (presentedPolynomialToTensor (A := A) J).toRingHom :=
  ⟨reduction_surj J⟩

/-- Coordinatewise reduction of a marked polynomial vector. -/
def presentedVectorToTensor :
    Free A m e →ₛₗ[(presentedPolynomialToTensor (A := A) J).toRingHom] (Fin e → 𝑆) where
  toFun x j := presentedPolynomialToTensor J (x j)
  map_add' x y := by ext j; exact map_add (presentedPolynomialToTensor J) (x j) (y j)
  map_smul' a x := by ext j; exact map_mul (presentedPolynomialToTensor J) a (x j)

private def reductionLinear : Free A m e →ₗ[A] (Fin e → 𝑆) where
  toFun := presentedVectorToTensor J
  map_add' := (presentedVectorToTensor J).map_add
  map_smul' a x := by
    ext j
    exact (presentedPolynomialToTensor J).toLinearMap.map_smul a (x j)

private theorem reductionVector_surj :
    Function.Surjective (presentedVectorToTensor (A := A) (e := e) J) := by
  intro x
  choose p hp using fun j : Fin e => reduction_surj J (x j)
  exact ⟨p,funext hp⟩

private theorem reductionVector_ker :
    LinearMap.ker (presentedVectorToTensor (A := A) (e := e) J) =
      (𝑰 • ⊤ : Kernel A m e) := by
  rw [← ker_reduceSupport]
  ext x
  simp only [LinearMap.mem_ker]
  constructor <;> intro h <;> ext j
  · change reduceSupport 𝑰 x j = 0
    apply (presentedBaseChange (A := A) J).symm.injective
    rw [map_zero]
    exact congrFun h j
  · change (presentedBaseChange (A := A) J).symm (reduceSupport 𝑰 x j) = 0
    rw [show reduceSupport 𝑰 x j = 0 from congrFun h j,map_zero]

private theorem relations_iff (W : Kernel A m e) :
    (∀ r ∈ J, ∀ j : Fin e, MvPolynomial.map (algebraMap K A) r • gen A m e j ∈ W) ↔
      (𝑰 • ⊤ : Kernel A m e) ≤ W := by
  constructor
  · intro h
    let L : Ideal (Pol A m) :=
      { carrier := {r | ∀ j : Fin e, r • gen A m e j ∈ W}
        zero_mem' := fun j => by simp
        add_mem' := fun {a b} ha hb j => by rw [add_smul]; exact W.add_mem (ha j) (hb j)
        smul_mem' := fun a r hr j => by rw [smul_eq_mul,mul_smul]; exact W.smul_mem a (hr j) }
    have hL : 𝑰 ≤ L := Ideal.map_le_iff_le_comap.mpr h
    apply Submodule.smul_le.mpr
    intro r hr x _
    rw [← (gen A m e).sum_repr x,Finset.smul_sum]
    apply W.sum_mem
    intro j _
    rw [smul_comm]
    exact W.smul_mem _ (hL hr j)
  · intro h r hr j
    exact h (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) trivial)

private def reduceQuotient (W : Kernel A m e) (hW : (𝑰 • ⊤ : Kernel A m e) ≤ W) :
    Target W ≃ₗ[A] ((Fin e → 𝑆) ⧸ Submodule.map (presentedVectorToTensor J) W) := by
  let W' := Submodule.map (presentedVectorToTensor J) W
  let f := (W'.mkQ.restrictScalars A).comp (reductionLinear J)
  have hker : LinearMap.ker f = W.restrictScalars A := by
    ext x
    rw [LinearMap.mem_ker]
    change W'.mkQ (presentedVectorToTensor J x) = 0 ↔ x ∈ W
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change x ∈ Submodule.comap (presentedVectorToTensor J) W' ↔ x ∈ W
    rw [Submodule.comap_map_eq,reductionVector_ker,sup_eq_left.mpr hW]
  have hf : Function.Surjective f := W'.mkQ_surjective.comp (reductionVector_surj J)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)

private abbrev rankFamily (V : Type) [AddCommGroup V] [Module A V] :=
  Module.Finite A V ∧ Module.Projective A V ∧
    ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] V) = n

private theorem rankFamily_congr {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module A V] [Module A W] (E : V ≃ₗ[A] W) :
    rankFamily (A := A) (n := n) V ↔ rankFamily (A := A) (n := n) W := by
  constructor
  · rintro ⟨hF,hP,hn⟩
    exact ⟨Module.Finite.equiv E,Module.Projective.of_equiv' E,fun p =>
      (E.baseChange A p.asIdeal.ResidueField V W).finrank_eq.symm.trans (hn p)⟩
  · rintro ⟨hF,hP,hn⟩
    exact ⟨Module.Finite.equiv E.symm,Module.Projective.of_equiv' E.symm,fun p =>
      (E.baseChange A p.asIdeal.ResidueField V W).finrank_eq.trans (hn p)⟩

private def presentedTensorKernels :
    AffinePresentedKernels (A := A) (e := e) (n := n) J ≃
      {V : Submodule 𝑆 (Fin e → 𝑆) // rankFamily (A := A) (n := n) ((Fin e → 𝑆) ⧸ V)} where
  toFun W :=
    let hW := (relations_iff J W.val).mp W.property.1
    ⟨W.val.map (presentedVectorToTensor J),
      (rankFamily_congr (reduceQuotient J W.val hW)).mp W.property.2⟩
  invFun V := by
    let W := V.val.comap (presentedVectorToTensor J)
    have hW : (𝑰 • ⊤ : Kernel A m e) ≤ W := by
      rw [← reductionVector_ker]
      exact Submodule.comap_mono bot_le
    have he : W.map (presentedVectorToTensor J) = V.val :=
      Submodule.map_comap_eq_of_surjective (reductionVector_surj J) _
    let E := (reduceQuotient J W hW).trans ((Submodule.quotEquivOfEq _ _ he).restrictScalars A)
    exact ⟨W,(relations_iff J W).mpr hW,(rankFamily_congr E).mpr V.property⟩
  left_inv W := by
    apply Subtype.ext
    change Submodule.comap (presentedVectorToTensor J)
      (Submodule.map (presentedVectorToTensor J) W.val) = W.val
    rw [Submodule.comap_map_eq,reductionVector_ker,
      sup_eq_left.mpr ((relations_iff J W.val).mp W.property.1)]
  right_inv V := Subtype.ext (Submodule.map_comap_eq_of_surjective (reductionVector_surj J) _)

/-- The sheaf quotient has finite projective sections of fiber rank `n` over
the coefficient ring. -/
def affineSheafFamily (P : Quotients 𝑀) : Prop :=
  rankFamily (A := A) (n := n) ((Fin e → 𝑆) ⧸ kernelEquiv 𝑀 P)

/-- Maps from an arbitrary affine coefficient scheme to the presented
Quot scheme classify actual marked quasi-coherent quotient sheaves on the
base-changed affine ambient scheme. -/
def presentedAffineSheafPoints :
    AffinePresentedPoints (A := A) (e := e) (n := n) J ≃
      {P : Quotients 𝑀 // affineSheafFamily (n := n) J P} :=
  (affinePresentedQuotientEquiv J).trans ((presentedTensorKernels J).trans
    ((kernelEquiv 𝑀).subtypeEquiv fun _ => Iff.rfl).symm)

/-- The annihilator support of every represented affine sheaf family is
finite over the affine test scheme. -/
theorem affineSheafFamily_finite_annihilator_support
    {P : Quotients 𝑀} (hP : affineSheafFamily (n := n) J P) :
    IsFinite (Spec.map (CommRingCat.ofHom
      (algebraMap A (𝑆 ⧸ Module.annihilator 𝑆 ((Fin e → 𝑆) ⧸ kernelEquiv 𝑀 P))))) := by
  let : Module.Finite A ((Fin e → 𝑆) ⧸ kernelEquiv 𝑀 P) := hP.1
  let := ChartRing.varType m
  let : Algebra.FiniteType A 𝑆 :=
    Algebra.FiniteType.of_surjective (presentedPolynomialToTensor J) (reduction_surj J)
  exact finite_annihilator_support A 𝑆 ((Fin e → 𝑆) ⧸ kernelEquiv 𝑀 P)


section Natural

variable {B : Type} [CommRing B] [Algebra K B] (j : A →ₐ[K] B)

private theorem presentedPolynomialToTensor_X (x : Var m) :
    presentedPolynomialToTensor (A := A) J (MvPolynomial.X x) =
      (1 : A) ⊗ₜ[K] (Ideal.Quotient.mk J (MvPolynomial.X x)) := by
  apply (presentedBaseChange (A := A) J).injective
  change (presentedBaseChange (A := A) J) ((presentedBaseChange (A := A) J).symm
    (Ideal.Quotient.mk _ (MvPolynomial.X x))) = _
  rw [AlgEquiv.apply_symm_apply,presentedBaseChange_tmul,one_smul,MvPolynomial.map_X]

private theorem presentedPolynomialToTensor_coefficient (p : Pol A m) :
    coefficientMap (S := Pol K m ⧸ J) j (presentedPolynomialToTensor J p) =
      presentedPolynomialToTensor J (MvPolynomial.map j.toRingHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,← MvPolynomial.algebraMap_eq,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes,AlgHom.commutes]
    rfl
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p x hx =>
    simp only [map_mul,MvPolynomial.map_X,presentedPolynomialToTensor_X,hx]
    simp [coefficientMap]

private theorem reduce_extend_comm (W : Kernel A m e) :
    Submodule.map (presentedVectorToTensor (A := B) J) (Change.extend j.toRingHom W) =
      extendFrameKernel j (Submodule.map (presentedVectorToTensor (A := A) J) W) := by
  unfold Change.extend extendFrameKernel
  rw [Submodule.map_span,Submodule.map_coe]
  apply congrArg (Submodule.span (B ⊗[K] (Pol K m ⧸ J)))
  rw [Set.image_image,Set.image_image]
  apply congrArg (fun f : Free A m e → (Fin e → B ⊗[K] (Pol K m ⧸ J)) => f '' (W : Set _))
  funext u i
  exact (presentedPolynomialToTensor_coefficient J j (u i)).symm

/-- The marked sheaf's section kernel is the reduction of the
representing polynomial kernel in the actual affine ambient algebra. -/
theorem presentedAffineSheafPoints_kernel
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    kernelEquiv 𝑀 (presentedAffineSheafPoints J q).val =
      Submodule.map (presentedVectorToTensor J) ((affinePresentedQuotientEquiv J) q).val :=
  (kernelEquiv 𝑀).apply_symm_apply _

/-- Reduction to the actual affine ambient preserves surjectivity of
multiplication by the marked polynomial. -/
theorem presentedAffineSheafPoints_multiplication_surjective_iff
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) (r : Pol A m) :
    Function.Surjective (quotientAction ((affinePresentedQuotientEquiv J) q).val r) ↔
      Function.Surjective (fun u : (Fin e → 𝑆) ⧸
        kernelEquiv 𝑀 (presentedAffineSheafPoints J q).val =>
        presentedPolynomialToTensor J r • u) := by
  rw [presentedAffineSheafPoints_kernel]
  let w := affinePresentedQuotientEquiv J q
  let W := w.val
  let V := W.map (presentedVectorToTensor J)
  let E := reduceQuotient J W ((relations_iff J W).mp w.property.1)
  have hE (u : Target W) :
      E (quotientAction W r u) = presentedPolynomialToTensor J r • E u := by
    obtain ⟨x,rfl⟩ := W.mkQ_surjective u
    change E (r • W.mkQ x) = _
    rw [← map_smul]
    change V.mkQ (presentedVectorToTensor J (r • x)) =
      presentedPolynomialToTensor J r • V.mkQ (presentedVectorToTensor J x)
    rw [LinearMap.map_smulₛₗ, map_smul]
    rfl
  change Function.Surjective (quotientAction W r) ↔ _
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h (E.symm x)
    exact ⟨E y,(hE y).symm.trans ((congrArg E hy).trans (E.apply_symm_apply x))⟩
  · intro h x
    obtain ⟨y,hy⟩ := h (E x)
    refine ⟨E.symm y,E.injective ?_⟩
    rw [hE, E.apply_symm_apply]
    exact hy

/-- The classification of marked quasi-coherent quotient sheaves on
affine tests commutes with scalar extension of the marked relations. -/
theorem presentedAffineSheafPoints_natural
    (q : AffinePresentedPoints (A := A) (e := e) (n := n) J) :
    kernelEquiv _ (presentedAffineSheafPoints J (changeAffinePresentedPoint J j q)).val =
      extendFrameKernel j (kernelEquiv 𝑀 (presentedAffineSheafPoints J q).val) := by
  rw [presentedAffineSheafPoints_kernel,presentedAffineSheafPoints_kernel,
    affinePresentedQuotientEquiv_natural]
  exact reduce_extend_comm J j ((affinePresentedQuotientEquiv J) q).val

end Natural

end HilbertQuarter.QuotScheme
