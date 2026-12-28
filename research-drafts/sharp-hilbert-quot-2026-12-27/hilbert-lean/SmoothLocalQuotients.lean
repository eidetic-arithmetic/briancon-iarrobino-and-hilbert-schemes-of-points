import SmoothJetCoordinates
import SmoothKernelDescent
import PunctualJetCharts
import BaseChange

open scoped TensorProduct

namespace HilbertQuarter.SmoothJets

open PolyModule Monomial QuotFunctor

variable {K S A : Type} [Field K] [CommRing S] [Algebra K S] [Field A] [Algebra K A]
  {m e n : ℕ} (c : Pol K m →ₐ[K] S) (hc : c.Etale) (x : S →ₐ[K] A) (hn : 0 < n)

local notation "J" => Jet (relativeAugmentation x) n

/-- The coefficient homomorphism to the actual smooth jet in centered coordinates. -/
noncomputable def polynomialToSupport : Pol A m →ₐ[A] J :=
  (pointedJetEquiv c x hc hn).toAlgHom.comp
    (Ideal.Quotient.mkₐ A (maximal A m ^ n))

theorem polynomialToSupport_surjective :
    Function.Surjective (polynomialToSupport c hc x hn) :=
  (pointedJetEquiv c x hc hn).surjective.comp (Ideal.Quotient.mkₐ_surjective A (maximal A m ^ n))

instance polynomialToSupport_ringHomSurjective :
    RingHomSurjective (polynomialToSupport c hc x hn).toRingHom :=
  ⟨polynomialToSupport_surjective c hc x hn⟩

/-- The presentation of the free module on a smooth finite jet by polynomials. -/
noncomputable def polynomialModuleToSupport :
    Free A m e →ₛₗ[(polynomialToSupport c hc x hn).toRingHom] (Fin e → J) where
  toFun p i := polynomialToSupport c hc x hn (p i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

theorem polynomialModuleToSupport_surjective :
    Function.Surjective (polynomialModuleToSupport (e := e) c hc x hn) := by
  intro p
  choose b hb using fun i : Fin e => polynomialToSupport_surjective c hc x hn (p i)
  exact ⟨b,funext hb⟩

/-- The projection of polynomial module coordinates is linear over the coefficient field. -/
noncomputable def polynomialModuleToSupportLinear : Free A m e →ₗ[A] (Fin e → J) where
  toFun := polynomialModuleToSupport c hc x hn
  map_add' := (polynomialModuleToSupport c hc x hn).map_add
  map_smul' a p := funext fun i => (polynomialToSupport c hc x hn).toLinearMap.map_smul a (p i)

theorem ker_polynomialModuleToSupport :
    LinearMap.ker (polynomialModuleToSupport (e := e) c hc x hn) = power A m e n := by
  let E : PolynomialJet A m n ≃ₐ[A] J := pointedJetEquiv c x hc hn
  have he (p : Free A m e) (i : Fin e) :
      polynomialModuleToSupport c hc x hn p i = E (reduceFree p i) := rfl
  rw [← ker_reduceFree]
  ext p
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor <;> intro h <;> funext i
  · have hi : E (reduceFree p i) = 0 := (he p i).symm.trans (congrFun h i)
    exact E.injective (hi.trans E.map_zero.symm)
  · rw [he]
    exact (congrArg E (congrFun h i)).trans E.map_zero

/-- Taking the inverse image of a smooth local quotient gives the same finite
quotient vector space in polynomial coordinates. -/
noncomputable def polynomialSupportQuotient (N : Submodule J (Fin e → J)) :
    (Free A m e ⧸ N.comap (polynomialModuleToSupport c hc x hn)) ≃ₗ[A]
      ((Fin e → J) ⧸ N) := by
  let q := (N.mkQ.restrictScalars A).comp (polynomialModuleToSupportLinear c hc x hn)
  have hq : Function.Surjective q := N.mkQ_surjective.comp
    (polynomialModuleToSupport_surjective c hc x hn)
  have hk : (N.comap (polynomialModuleToSupport c hc x hn)).restrictScalars A = LinearMap.ker q := by
    ext p
    change polynomialModuleToSupport c hc x hn p ∈ N ↔
      N.mkQ (polynomialModuleToSupport c hc x hn p) = 0
    exact (Submodule.Quotient.mk_eq_zero N).symm
  exact ((Submodule.Quotient.restrictScalarsEquiv A _).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans (q.quotKerEquivOfSurjective hq)

/-- In centered polynomial coordinates a finite smooth jet quotient is a
punctual quotient of the same colength. -/
theorem quotientPoint_comap_polynomialSupport (N : Submodule J (Fin e → J))
    [Module.Finite A ((Fin e → J) ⧸ N)]
    (hdim : Module.finrank A ((Fin e → J) ⧸ N) = n) :
    Coverage.QuotPoint n true (N.comap (polynomialModuleToSupport c hc x hn)) := by
  let E := polynomialSupportQuotient c hc x hn N
  refine ⟨Module.Finite.equiv E.symm,E.finrank_eq.trans hdim,fun _ => ?_⟩
  rw [← ker_polynomialModuleToSupport c hc x hn]
  intro p hp
  change polynomialModuleToSupport c hc x hn p ∈ N
  rw [LinearMap.mem_ker.mp hp]
  exact N.zero_mem

variable {B : Type} [Field B] [Algebra K B]

/-- The polynomial presentations of the smooth jet module commute entrywise
with coefficient extension. -/
theorem polynomialModuleToSupport_natural (j : A →ₐ[K] B) (p : Free A m e) (i : Fin e) :
    coefficientJetMap j x n (polynomialModuleToSupport c hc x hn p i) =
      polynomialModuleToSupport c hc (j.comp x) hn (Change.coeff j.toRingHom p) i :=
  pointedJetEquiv_natural c hc j x hn (p i)

variable {L : MatrixChart.Frame m e} [Finite (Jets.Col L)]
  {E : Type} [Field E] [Algebra E A] [Algebra E B]

/-- A normalized punctual polynomial chart yields a smooth jet quotient on
any coefficient field. -/
noncomputable def chartSupportKernel (hL : ChartRing.Valid L n)
    (p : ChartRing.Ring E L n true →ₐ[E] A) : Submodule J (Fin e → J) :=
  (QuotFunctor.represents L E A hL true p).val.map (polynomialModuleToSupport c hc x hn)

theorem chartSupportKernel_length (hL : ChartRing.Valid L n)
    (p : ChartRing.Ring E L n true →ₐ[E] A) :
    Module.Finite A ((Fin e → J) ⧸ chartSupportKernel c hc x hn hL p) ∧
      Module.finrank A ((Fin e → J) ⧸ chartSupportKernel c hc x hn hL p) = n := by
  let Q := QuotFunctor.represents L E A hL true p
  let N := chartSupportKernel c hc x hn hL p
  have h : N.comap (polynomialModuleToSupport c hc x hn) = Q.val := by
    apply Submodule.comap_map_eq_self
    rw [ker_polynomialModuleToSupport]
    exact Q.property.2 rfl
  let F := polynomialSupportQuotient c hc x hn N
  have hQ := Coverage.fromChart Q.val hL Q.property
  rw [← h] at hQ
  let : Module.Finite A (Target (N.comap (polynomialModuleToSupport c hc x hn))) := hQ.1
  exact ⟨Module.Finite.equiv F,F.finrank_eq.symm.trans hQ.2.1⟩

/-- Extending the coefficient field sends every vector in a local chart's
kernel into the smooth jet kernel of the same normalized chart. -/
theorem chartSupportKernel_coefficient_mem (hL : ChartRing.Valid L n)
    (j : A →ₐ[K] B) (jE : A →ₐ[E] B) (hj : j.toRingHom = jE.toRingHom)
    (p : ChartRing.Ring E L n true →ₐ[E] A) (v : Fin e → J)
    (hv : v ∈ chartSupportKernel c hc x hn hL p) :
    (fun i => coefficientJetMap j x n (v i)) ∈
      chartSupportKernel c hc (j.comp x) hn hL (jE.comp p) := by
  obtain ⟨s,hs,rfl⟩ := hv
  refine ⟨Change.coeff j.toRingHom s,?_,?_⟩
  · rw [Change.natural L hL true jE p, Change.extend, ← hj]
    exact Submodule.subset_span ⟨s,hs,rfl⟩
  · exact funext fun i => (polynomialModuleToSupport_natural c hc x hn j s i).symm

/-- Every local length-`n` jet quotient is classified in at least one normalized
punctual affine chart over any field of definition of the coefficients. -/
theorem exists_chartSupportKernel (N : Submodule J (Fin e → J))
    [Module.Finite A ((Fin e → J) ⧸ N)]
    (hdim : Module.finrank A ((Fin e → J) ⧸ N) = n) :
    ∃ (L : MatrixChart.Frame m e) (hL : ChartRing.Valid L n),
      letI := ChartRing.colType L hL
      ∃ p : ChartRing.Ring E L n true →ₐ[E] A, chartSupportKernel c hc x hn hL p = N := by
  let Q := N.comap (polynomialModuleToSupport c hc x hn)
  have hQ := quotientPoint_comap_polynomialSupport c hc x hn N hdim
  obtain ⟨L,hL,_,p,hp⟩ := (Coverage.covered_iff Q E).mp hQ
  let : Fintype (Jets.Col L) := ChartRing.colType L hL
  refine ⟨L,hL,p,?_⟩
  change Submodule.map (polynomialModuleToSupport c hc x hn) (QuotFunctor.represents L E A hL true p).val = _
  rw [hp]
  exact Submodule.map_comap_eq_of_surjective (polynomialModuleToSupport_surjective c hc x hn) N

end HilbertQuarter.SmoothJets
