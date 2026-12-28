import SmoothLocalQuotients
import SmoothAwayCoordinates

/-! # Punctual quotient charts in chosen finite-jet coordinates -/

namespace HilbertQuarter.SmoothJets

open PolyModule QuotFunctor
open scoped TensorProduct

variable {A R : Type} [Field A] [CommRing R] [Algebra A R]
  {m e n : ℕ} (E : PolynomialJet A m n ≃ₐ[A] R)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Transfer finite free module coordinates along a chosen jet equivalence. -/
noncomputable def jetCoordinateVector :
    letI := RingHomInvPair.of_ringEquiv E.toRingEquiv
    letI := RingHomInvPair.of_ringEquiv_symm E.toRingEquiv
    (Fin e → PolynomialJet A m n) ≃ₛₗ[(↑E.toRingEquiv : PolynomialJet A m n →+* R)] (Fin e → R) :=
  coordinatesEquiv E (Pi.basisFun _ _)

@[simp] theorem jetCoordinateVector_apply (v : Fin e → PolynomialJet A m n) (i : Fin e) :
    jetCoordinateVector E v i = E (v i) := by
  simp [jetCoordinateVector, coordinatesEquiv, Pi.basisFun_equivFun]; rfl

/-- The smooth jet quotient kernel on the original affine module. -/
noncomputable def coordinateSupportKernel {K : Type} [Field K] [Algebra K A]
    {L : MatrixChart.Frame m e} [Finite (Jets.Col L)] (hL : ChartRing.Valid L n)
    (p : ChartRing.Ring K L n true →ₐ[K] A) : Submodule R (Fin e → R) :=
  Submodule.map (jetCoordinateVector E).toLinearMap ((represents L K A hL true p).val.map reduceFree)

theorem coordinateSupportKernel_length {K : Type} [Field K] [Algebra K A]
    {L : MatrixChart.Frame m e} [Finite (Jets.Col L)] (hL : ChartRing.Valid L n)
    (p : ChartRing.Ring K L n true →ₐ[K] A) :
    Module.Finite A ((Fin e → R) ⧸ coordinateSupportKernel E hL p) ∧
      Module.finrank A ((Fin e → R) ⧸ coordinateSupportKernel E hL p) = n := by
  let Q := represents L K A hL true p
  let N : Submodule (PolynomialJet A m n) (Fin e → PolynomialJet A m n) :=
    Q.val.map reduceFree
  have he : N.comap (reduceFree (A := A) (m := m) (e := e) (n := n)) = Q.val :=
    Submodule.comap_map_eq_self (ker_reduceFree.trans_le (Q.property.2 rfl))
  let eqv := reducedQuotientEquiv N
  have hQ := Coverage.fromChart Q.val hL Q.property
  rw [← he] at hQ
  let : Module.Finite A (Target (N.comap reduceFree)) := hQ.1
  let u := eqv.trans (quotientBaseLinearEquiv E (jetCoordinateVector E) N)
  exact ⟨Module.Finite.equiv u, u.finrank_eq.symm.trans hQ.2.1⟩

/-- A normalized chart of the polynomial truncation describes each finite
quotient in any chosen coordinates. -/
theorem exists_coordinateSupportKernel {K : Type} [Field K] [Algebra K A]
    (W : Submodule R (Fin e → R)) [Module.Finite A ((Fin e → R) ⧸ W)]
    (hdim : Module.finrank A ((Fin e → R) ⧸ W) = n) :
    ∃ (L : MatrixChart.Frame m e) (hL : ChartRing.Valid L n),
      letI := ChartRing.colType L hL
      ∃ p : ChartRing.Ring K L n true →ₐ[K] A, coordinateSupportKernel E hL p = W := by
  let v := jetCoordinateVector (e := e) E
  let N := W.comap v.toLinearMap
  have hmap : N.map v.toLinearMap = W :=
    Submodule.map_comap_eq_of_surjective v.surjective W
  let p₁ : ((Fin e → PolynomialJet A m n) ⧸ N) ≃ₗ[A] ((Fin e → R) ⧸ W) :=
    (quotientBaseLinearEquiv E v N).trans
      ((Submodule.quotEquivOfEq _ _ hmap).restrictScalars A)
  let Q := N.comap (reduceFree (A := A) (m := m) (n := n) (e := e))
  let p₂ := (reducedQuotientEquiv N).trans p₁
  have hQ : Coverage.QuotPoint n true Q := by
    refine ⟨Module.Finite.equiv p₂.symm, p₂.finrank_eq.trans hdim, fun _ => ?_⟩
    rw [← ker_reduceFree]
    exact Submodule.comap_mono bot_le
  obtain ⟨L,hL,_,a,ha⟩ := (Coverage.covered_iff Q K).mp hQ
  let : Fintype (Jets.Col L) := ChartRing.colType L hL
  refine ⟨L,hL,a,?_⟩
  unfold coordinateSupportKernel
  rw [ha, Submodule.map_comap_eq_of_surjective reduceFree_surjective]
  exact hmap

section Naturality

variable {K S B C : Type} [Field K] [CommRing S] [Algebra K S]
    [Field B] [Field C] [Algebra K B] [Algebra K C]
    (g : S) (c : Pol K m →ₐ[K] Localization.Away g) (hc : c.Etale)
    (x : S →ₐ[K] B) (hx : IsUnit (x g)) (hn : 0 < n)

variable {Q : Type} [Field Q] [Algebra Q B] [Algebra Q C]
    {L : MatrixChart.Frame m e} [Finite (Jets.Col L)] (hL : ChartRing.Valid L n)

/-- In principal-open coordinates the kernel of a normalized chart transfers
into the same original affine jet kernel after changing coefficients. -/
theorem coordinateSupportKernel_coefficient_mem (j : B →ₐ[K] C) (jQ : B →ₐ[Q] C)
    (hj : j.toRingHom = jQ.toRingHom) (p : ChartRing.Ring Q L n true →ₐ[Q] B)
    (v : Fin e → Jet (relativeAugmentation x) n)
    (hv : v ∈ coordinateSupportKernel (awayPointedJetEquiv g c hc x hx hn) hL p) :
    (fun i => coefficientJetMap j x n (v i)) ∈
      coordinateSupportKernel (awayPointedJetEquiv g c hc (j.comp x) (hx.map j) hn)
        hL (jQ.comp p) := by
  obtain ⟨z,hz,rfl⟩ := hv
  obtain ⟨u,hu,rfl⟩ := hz
  refine ⟨reduceFree (Change.coeff j.toRingHom u),⟨_,?_,rfl⟩,?_⟩
  · rw [Change.natural L hL true jQ p, Change.extend, ← hj]
    exact Submodule.subset_span ⟨u,hu,rfl⟩
  · funext i
    calc
      _ = awayPointedJetEquiv g c hc (j.comp x) (hx.map j) hn
          (reduceFree (Change.coeff j.toRingHom u) i) := jetCoordinateVector_apply _ _ _
      _ = coefficientJetMap j x n (awayPointedJetEquiv g c hc x hx hn (reduceFree u i)) :=
        (awayPointedJetEquiv_natural g c hc x hx j hn (u i)).symm
      _ = _ := congrArg (coefficientJetMap j x n) (jetCoordinateVector_apply _ _ _).symm

end Naturality

end HilbertQuarter.SmoothJets
