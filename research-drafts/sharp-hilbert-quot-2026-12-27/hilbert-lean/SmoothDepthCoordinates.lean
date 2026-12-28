import SmoothJetIdeal

/-! # Coordinates on smaller powers in a primary neighborhood -/
noncomputable section
namespace HilbertQuarter.SmoothJets
open PolyModule

variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
  {m v : ℕ} (x : R →ₐ[F] F) (E : PolynomialJet F m v ≃ₐ[F] Jet x v) (hv : 0 < v)

/-- Restriction from the full primary neighborhood to any smaller depth. -/
def depthMap {s : ℕ} (hs : s ≤ v) : Jet x v →ₐ[F] Jet x s :=
  Ideal.quotientMapₐ _ (AlgHom.id F R) (Ideal.pow_le_pow_right hs)

@[simp] theorem depthMap_mk {s : ℕ} (hs : s ≤ v) (u : R) :
    depthMap x hs (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ u := rfl

theorem depthMap_surjective {s : ℕ} (hs : s ≤ v) :
    Function.Surjective (depthMap x hs) := by
  intro u
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
  exact ⟨Ideal.Quotient.mk _ a,rfl⟩

theorem depthMap_ker {s : ℕ} (hs : s ≤ v) :
    RingHom.ker (depthMap x hs).toRingHom = RingHom.ker (residue x hv).toRingHom ^ s := by
  let J := RingHom.ker x.toRingHom
  let π := Ideal.Quotient.mk (J ^ v)
  have hπ : (depthMap x hs).toRingHom.comp π = Ideal.Quotient.mk (J ^ s) := rfl
  have hres : (residue x hv).toRingHom.comp π = x.toRingHom := rfl
  have h : RingHom.ker (residue x hv).toRingHom = J.map π := by
    rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective
      (RingHom.ker (residue x hv).toRingHom), RingHom.comap_ker,hres]
  rw [h, ← Ideal.map_pow, ← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective
    (RingHom.ker (depthMap x hs).toRingHom), RingHom.comap_ker, hπ, Ideal.mk_ker]

/-- Pointed coordinates descend through every smaller intrinsic power. -/
def depthCoordinates {s : ℕ} (hs : s ≤ v) : PolynomialJet F m s ≃ₐ[F] Jet x s := by
  let f := (depthMap x hs).comp (jetCoordinates x E)
  have h : RingHom.ker f.toRingHom = maximal F m ^ s := by
    change RingHom.ker ((depthMap x hs).toRingHom.comp (jetCoordinates x E).toRingHom) = _
    rw [← RingHom.comap_ker, depthMap_ker x hv hs, ← jetCoordinates_map_maximal x E hv s,
      Ideal.comap_map_of_surjective (jetCoordinates x E).toRingHom (jetCoordinates_surjective x E)]
    exact sup_of_le_left (show RingHom.ker (jetCoordinates x E).toRingHom ≤ maximal F m ^ s by
      intro z hz
      have h0 : E (Ideal.Quotient.mk (maximal F m ^ v) z) = 0 := hz
      exact Ideal.pow_le_pow_right hs (Ideal.Quotient.eq_zero_iff_mem.mp
        (E.injective (h0.trans E.map_zero.symm))))
  exact (Ideal.quotientEquivAlgOfEq F h.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective ((depthMap_surjective x hs).comp
      (jetCoordinates_surjective x E)))

@[simp] theorem depthCoordinates_mk {s : ℕ} (hs : s ≤ v) (u : Pol F m) :
    depthCoordinates x E hv hs (Ideal.Quotient.mk _ u) =
      depthMap x hs (jetCoordinates x E u) := rfl

end HilbertQuarter.SmoothJets
