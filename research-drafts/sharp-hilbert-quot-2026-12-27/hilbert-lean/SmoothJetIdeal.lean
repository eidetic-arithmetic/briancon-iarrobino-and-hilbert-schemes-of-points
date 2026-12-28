import SmoothLocalCoordinates
import MeshChartJetAlgebra

/-! # Ideal powers under coordinates on a smooth jet -/
noncomputable section
namespace HilbertQuarter.SmoothJets

open PolyModule MvPolynomial

variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
  {m v : ℕ} (x : R →ₐ[F] F) (E : PolynomialJet F m v ≃ₐ[F] Jet x v) (hv : 0 < v)

def jetCoordinates : Pol F m →ₐ[F] Jet x v :=
  E.toAlgHom.comp (Ideal.Quotient.mkₐ F (maximal F m ^ v))

theorem jetCoordinates_surjective : Function.Surjective (jetCoordinates x E) :=
  E.surjective.comp Ideal.Quotient.mk_surjective

theorem jetCoordinates_residue :
    (residue x hv).comp (jetCoordinates x E) = MvPolynomial.aeval (fun _ => (0 : F)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.aeval_X]
  let f := (residue x hv).comp (jetCoordinates x E)
  have hpow : f (MvPolynomial.X i)^v = 0 := by
    rw [← map_pow]
    change residue x hv (E (Ideal.Quotient.mk (maximal F m ^ v) (MvPolynomial.X i ^ v))) = 0
    have hx : MvPolynomial.X i ∈ maximal F m := Ideal.subset_span (Set.mem_range_self i)
    have h := Ideal.pow_mem_pow hx v
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero,map_zero]
  exact eq_zero_of_pow_eq_zero hpow

theorem jetCoordinates_map_maximal (s : ℕ) :
    (maximal F m ^ s).map (jetCoordinates x E).toRingHom =
      RingHom.ker (residue x hv).toRingHom ^ s := by
  have h : (RingHom.ker (residue x hv).toRingHom).comap (jetCoordinates x E).toRingHom =
      maximal F m := by
    rw [RingHom.comap_ker]
    change RingHom.ker ((residue x hv).comp (jetCoordinates x E)).toRingHom = maximal F m
    rw [jetCoordinates_residue x E hv, ker_aeval_zero]
    rfl
  rw [Ideal.map_pow, ← h, Ideal.map_comap_of_surjective (jetCoordinates x E).toRingHom (jetCoordinates_surjective x E)]

end HilbertQuarter.SmoothJets
