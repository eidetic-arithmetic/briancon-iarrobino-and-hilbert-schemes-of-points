import PresentedQuotPrincipalKernel

/-! # Re-charting an action on a chosen monomial basis -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.QuotScheme
open ChartRing ChartPoints MatrixChart Jets Monomial Overlap PolyModule QuotFunctor QuotPrincipal

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module A V]
    {m e n : ℕ} (i : Index m e n) (J : Ideal (Pol K m))
    (ρ : Pol A m →ₐ[A] Module.End A V) (v : Fin e → V)

/-- Read the chosen terms in an arbitrary module with a polynomial action
and a marked list of generator vectors. -/
def actionBasis : Space i.L A →ₗ[A] V :=
  (QuotPrincipal.read ρ v).comp (sectionMap i.L A)

private noncomputable def actionReadEquiv (h : Function.Surjective (QuotPrincipal.read ρ v)) :
    Target (QuotPrincipal.actionKernel ρ v) ≃ₗ[A] V := by
  let N := QuotPrincipal.actionKernel ρ v
  have he : N.restrictScalars A = LinearMap.ker (QuotPrincipal.read ρ v) := rfl
  exact ((Submodule.Quotient.restrictScalarsEquiv A N).symm.trans
    (Submodule.quotEquivOfEq _ _ he)).trans ((QuotPrincipal.read ρ v).quotKerEquivOfSurjective h)

private theorem actionBasis_inChart (h : Function.Bijective (actionBasis i ρ v)) :
    InChart i.L n false (QuotPrincipal.actionKernel ρ v) := by
  have hsurj : Function.Surjective (QuotPrincipal.read ρ v) := fun y => by
    obtain ⟨a,ha⟩ := h.surjective y
    exact ⟨sectionMap i.L A a,ha⟩
  let E := actionReadEquiv ρ v hsurj
  refine ⟨E.bijective.of_comp_iff' _ |>.mp ?_,by simp⟩
  exact h

private theorem action_read_single (j : Fin e) :
    QuotPrincipal.read ρ v (gen A m e j) = v j := by
  change (∑ k, ρ (gen A m e j k) (v k)) = _
  rw [Finset.sum_eq_single j]
  · simp [gen,Pi.basisFun_apply]
  · intro k _ hk
    simp [gen,Pi.basisFun_apply,hk]
  · simp

set_option maxHeartbeats 800000 in
/-- A chosen word basis normalizes a polynomial action into the actual
presented Quot chart. The quotient action and generators are intertwined
by the chosen basis map, over arbitrary test coefficient rings. -/
theorem rechart_presented_action (h : Function.Bijective (actionBasis i ρ v))
    (hJ : ∀ r ∈ J, ρ (MvPolynomial.map (algebraMap K A) r) = 0) :
    ∃ p : PresentedChart i J →ₐ[K] A,
      presentedPolynomialKernel i J p = QuotPrincipal.actionKernel ρ v ∧
      (∀ a u, actionBasis i ρ v (presentedPolynomialAction i J p a u) =
        ρ a (actionBasis i ρ v u)) ∧
      ∀ j, actionBasis i ρ v (presentedGenerators i J p j) = v j := by
  let N := QuotPrincipal.actionKernel ρ v
  have hrel (a : Pol K m) (ha : a ∈ J) (j : Fin e) :
      MvPolynomial.map (algebraMap K A) a • gen A m e j ∈ N := by
    change QuotPrincipal.read ρ v (_ • _) = 0
    rw [QuotPrincipal.read_smul,hJ a ha,LinearMap.zero_apply]
  let Q := (presentedBasisChart (A := A) J i)
  let p := Q.symm ⟨⟨N,actionBasis_inChart i ρ v h⟩,hrel⟩
  have hp : presentedPolynomialKernel i J p = N :=
    congrArg (fun w => w.val.val) (Q.apply_symm_apply ⟨⟨N,actionBasis_inChart i ρ v h⟩,hrel⟩)
  let σ := presentedPolynomialAction i J p
  let w := presentedGenerators i J p
  have hs (a : Space i.L A) : QuotPrincipal.read σ w (sectionMap i.L A a) = a :=
    QuotFunctor.split i.L _ _ (points K A i.L i.h false (presentedUnderlying i J p)).property a
  have he (a : Free A m e) : actionBasis i ρ v (QuotPrincipal.read σ w a) = QuotPrincipal.read ρ v a := by
    let u := QuotPrincipal.read σ w a
    have hz : a - sectionMap i.L A u ∈ presentedPolynomialKernel i J p := by
      change QuotPrincipal.read σ w (_ - _) = 0
      rw [map_sub,hs,sub_self]
    have hmem : a - sectionMap i.L A u ∈ N := hp ▸ hz
    have hz' : QuotPrincipal.read ρ v (a - sectionMap i.L A u) = 0 := hmem
    rw [map_sub,sub_eq_zero] at hz'
    exact hz'.symm
  refine ⟨p,hp,?_,?_⟩
  · intro a u
    have ha := he (a • sectionMap i.L A u)
    rwa [QuotPrincipal.read_smul,QuotPrincipal.read_smul,hs] at ha
  · intro j
    have hj := he (gen A m e j)
    rwa [action_read_single,action_read_single] at hj

/-- The determinant in any specified basis of the ambient coefficient
module tests whether the chosen words are a basis. -/
theorem actionBasis_isUnit_iff (b : Module.Basis (Col i.L) A V) :
    IsUnit (((basis i.L A).equiv b (Equiv.refl _)).symm.toLinearMap.comp
      (actionBasis i ρ v)).det ↔ Function.Bijective (actionBasis i ρ v) := by
  rw [← LinearMap.isUnit_iff_isUnit_det,Module.End.isUnit_iff]
  exact ((basis i.L A).equiv b (Equiv.refl _)).symm.bijective.of_comp_iff' _

variable {H X : Type} [Field H] [AddCommGroup X] [Module H X] [Module.Finite H X]

/-- Over a field an actual finite-dimensional quotient action admits a
normalizing basis of words of total degree strictly below its length. -/
theorem exists_short_actionBasis (τ : Pol H m →ₐ[H] Module.End H X) (w : Fin e → X)
    (hs : Function.Surjective (QuotPrincipal.read τ w)) (hd : Module.finrank H X = n) :
    ∃ j : Index m e n, Coverage.Short j.L n ∧ Function.Bijective (actionBasis j τ w) := by
  let W := QuotPrincipal.actionKernel τ w
  let E := actionReadEquiv τ w hs
  let : Module.Finite H (Target W) := Module.Finite.equiv E.symm
  have hq : Coverage.QuotPoint n false W := ⟨inferInstance,E.finrank_eq.trans hd,by simp⟩
  obtain ⟨L,hL,hS,hChart⟩ := Coverage.cover W hq
  let j : Index m e n := ⟨L,hL⟩
  refine ⟨j,hS,?_⟩
  exact E.bijective.comp hChart.1

end HilbertQuarter.QuotScheme
