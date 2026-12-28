import SmoothJetIdeal

/-! # Transfer of chart jets to the original primary quotient -/
noncomputable section
open scoped Classical
namespace HilbertQuarter.SmoothJets

open PolyModule QuotFunctor ChartRing ChartPoints MatrixChart Jets Monomial Box
attribute [local instance] varType

variable {F R E₀ : Type} [Field F] [CommRing R] [Algebra F R] [Field E₀] [Algebra E₀ F]
  {m e v : ℕ} {L : Frame m e} [Finite (Col L)] (hL : Valid L v)
  (a : Ring E₀ L v true →ₐ[E₀] F) (x : R →ₐ[F] F)
  (E : PolynomialJet F m v ≃ₐ[F] Jet x v)

abbrev record := ChartPoints.points E₀ F L hL true a
abbrev primaryKernel := coordinateSupportKernel E hL a
abbrev primaryModule := (Fin e → Jet x v) ⧸ primaryKernel hL a x E
abbrev primaryRead := PolyModule.read (ops L (record hL a).val) (record hL a).property.1
  (generators L (record hL a).val)

private abbrev polynomialKernel := (QuotFunctor.represents L E₀ F hL true a).val
private abbrev reducedKernel := (polynomialKernel hL a).map
  (reduceFree (A := F) (m := m) (e := e) (n := v))

private theorem reducedKernel_comap :
    (reducedKernel hL a).comap (reduceFree (A := F) (m := m) (e := e) (n := v)) =
      polynomialKernel hL a :=
  Submodule.comap_map_eq_self
    (ker_reduceFree.trans_le ((QuotFunctor.represents L E₀ F hL true a).property.2 rfl))

/-- The chart basis gives an equivalence with the actual primary module. -/
def coordinatePrimaryEquiv : Space L F ≃ₗ[F] primaryModule hL a x E :=
  ((LinearEquiv.ofBijective (basisMap L (polynomialKernel hL a))
    (QuotFunctor.represents L E₀ F hL true a).property.1).trans
    ((Submodule.quotEquivOfEq _ _ (reducedKernel_comap hL a).symm).restrictScalars F)).trans
    ((reducedQuotientEquiv (reducedKernel hL a)).trans
      (quotientBaseLinearEquiv E (jetCoordinateVector E) (reducedKernel hL a)))

theorem coordinatePrimaryEquiv_read (w : Free F m e) :
    coordinatePrimaryEquiv hL a x E (primaryRead hL a w) =
      (primaryKernel hL a x E).mkQ (jetCoordinateVector E (reduceFree w)) := by
  change _ = Submodule.Quotient.mk _
  unfold coordinatePrimaryEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
  rw [show basisMap L (polynomialKernel hL a) (primaryRead hL a w) =
    Submodule.Quotient.mk w from QuotFunctor.modulo L _ _ (record hL a).property w]
  rfl

private def transportFree :
    Free F m e →ₛₗ[(jetCoordinates x E).toRingHom] (Fin e → Jet x v) where
  toFun w := jetCoordinateVector E (reduceFree w)
  map_add' u w := by
    funext i
    change jetCoordinateVector E (reduceFree (u+w)) i = _
    simp only [jetCoordinateVector_apply, map_add, Pi.add_apply]
  map_smul' c w := by
    funext i
    change jetCoordinateVector E (reduceFree (c • w)) i =
      jetCoordinates x E c * jetCoordinateVector E (reduceFree w) i
    simp only [jetCoordinateVector_apply]
    change E (Ideal.Quotient.mk (maximal F m ^ v) (c * w i)) =
      E (Ideal.Quotient.mk (maximal F m ^ v) c) * E (Ideal.Quotient.mk (maximal F m ^ v) (w i))
    rw [map_mul,map_mul]

private theorem transportFree_surjective : Function.Surjective (transportFree (e := e) x E) :=
  (jetCoordinateVector E).surjective.comp reduceFree_surjective

private instance : RingHomSurjective (jetCoordinates x E).toRingHom :=
  ⟨jetCoordinates_surjective x E⟩

private def transportRead :
    Free F m e →ₛₗ[(jetCoordinates x E).toRingHom] primaryModule hL a x E :=
  (primaryKernel hL a x E).mkQ.comp (transportFree x E)

private theorem transportRead_surjective : Function.Surjective (transportRead hL a x E) :=
  (primaryKernel hL a x E).mkQ_surjective.comp (transportFree_surjective x E)

private theorem transportRead_power (hv : 0 < v) (s : ℕ) :
    (power F m e s).map (transportRead hL a x E) =
      RingHom.ker (residue x hv).toRingHom ^ s • (⊤ : Submodule (Jet x v) (primaryModule hL a x E)) := by
  rw [← jetCoordinates_map_maximal x E hv s]
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.smul_le.mpr
    intro b hb w _
    change transportRead hL a x E (b • w) ∈
      (maximal F m ^ s).map (jetCoordinates x E).toRingHom •
        (⊤ : Submodule (Jet x v) (primaryModule hL a x E))
    rw [map_smulₛₗ]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hb) Submodule.mem_top
  · apply Submodule.smul_le.mpr
    intro b hb w _
    obtain ⟨c,hc,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (jetCoordinates_surjective x E)).mp hb
    obtain ⟨w,rfl⟩ := transportRead_surjective hL a x E w
    exact ⟨c • w,Submodule.smul_mem_smul hc Submodule.mem_top,
      (map_smulₛₗ (transportRead hL a x E) c w)⟩

/-- The word tail is precisely the intrinsic maximal-ideal power in the
actual primary quotient. -/
theorem coordinatePrimaryEquiv_tail (hv : 0 < v) (s : ℕ) :
    (chartTail L (record hL a).val s).map (coordinatePrimaryEquiv hL a x E).toLinearMap =
      (RingHom.ker (residue x hv).toRingHom ^ s •
        (⊤ : Submodule (Jet x v) (primaryModule hL a x E))).restrictScalars F := by
  rw [chartTail_eq_power L (record hL a).property,← Submodule.map_comp,
    ← transportRead_power hL a x E hv s]
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(coordinatePrimaryEquiv_read hL a x E z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,coordinatePrimaryEquiv_read hL a x E z⟩

theorem coordinatePrimaryEquiv_action (p : Pol F m) (u : Space L F) :
    coordinatePrimaryEquiv hL a x E
      (PolyModule.rep (ops L (record hL a).val) (record hL a).property.1 p u) =
        jetCoordinates x E p • coordinatePrimaryEquiv hL a x E u := by
  let w := sectionMap L F u
  have hw : primaryRead hL a w = u :=
    QuotFunctor.split L _ _ (record hL a).property _
  rw [← hw, ← PolyModule.read_smul, coordinatePrimaryEquiv_read,
    coordinatePrimaryEquiv_read]
  change transportRead hL a x E (p • w) = jetCoordinates x E p • transportRead hL a x E w
  exact (transportRead hL a x E).map_smulₛₗ p w

end HilbertQuarter.SmoothJets
