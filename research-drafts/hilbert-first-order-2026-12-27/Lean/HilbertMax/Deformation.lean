import HilbertMax.QuotientRank

/-!
# Embedded first-order deformations of a finite affine subscheme

The fiber uses actual ideals in the polynomial ring over the dual
numbers. Reduction is the ideal map along the coefficient projection.
The quotient must be free of the original rank over the dual numbers.
-/

noncomputable section
namespace HilbertMax.FirstOrder
open Module MvPolynomial TrivSqZeroExt
open scoped DualNumber

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {r n : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)} {J : Ideal (Thick K r)}

theorem epsilon_exact {V : Type*} [AddCommGroup V] [Module K[ε] V]
    (e : V →ₗ[K[ε]] (Fin n → K[ε])) (hs : Function.Surjective e) (v : V)
    (hv : (ε : K[ε]) • e v = 0) : ∃ u, e ((ε : K[ε]) • u) = e v := by
  have hd (i : Fin n) : (e v i).fst = 0 := by
    have hi := congrArg TrivSqZeroExt.snd (congrFun hv i)
    simpa [Pi.smul_apply,smul_eq_mul] using hi
  obtain ⟨u,hu⟩ := hs (fun i => inl (e v i).snd)
  refine ⟨u,?_⟩
  rw [map_smul,hu]
  funext i
  apply TrivSqZeroExt.ext <;> simp [Pi.smul_apply,smul_eq_mul,hd]

theorem pure_of_free (h : J.map base = I) (hf : FreeFiber J n) : Pure I J := by
  obtain ⟨Q,hs,hQ⟩ := hf
  intro p hp hb
  let x := liftPoly (part p)
  have hx : (ε : K[ε]) • x = p := by
    apply FirstOrder.ext
    · rw [base_eps,hb]
    rw [part_eps,base_lift]
  have hmem (q : Thick K r) : Q q = 0 ↔ q ∈ J := by rw [← LinearMap.mem_ker,hQ]; rfl
  have hz : (ε : K[ε]) • Q x = 0 := by
    rw [← map_smul,hx]
    exact (hmem _).mpr hp
  obtain ⟨q,hu⟩ := epsilon_exact Q hs x hz
  have hq : x - (ε : K[ε]) • q ∈ J := by
    have ht : Q (x - (ε : K[ε]) • q) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact hu.symm
    exact (hmem _).mp ht
  have ht := Ideal.mem_map_of_mem base hq
  rwa [h,map_sub,base_eps,sub_zero,base_lift] at ht

def Fiber (I : Ideal (Poly K r)) :=
  {J : Ideal (Thick K r) // J.map base = I ∧ FreeQuotient K[ε] (A := Thick K r) J (lengthK I)}

def tangentEquiv (I : Ideal (Poly K r)) [FiniteDimensional K (Poly K r ⧸ I)] :
    Tangent I ≃ Fiber I :=
  Equiv.ofBijective (fun f => ⟨graph f,graph_reduction f,(freeFiber_iff _).mp (graph_free f)⟩) (by
    constructor
    · exact fun f g he => graph_unique f g (congrArg Subtype.val he)
    rintro ⟨J,h,hf⟩
    obtain ⟨f,he⟩ := graph_exists h (pure_of_free h ((freeFiber_iff _).mpr hf))
    exact ⟨f,Subtype.ext he⟩)

theorem tangentEquiv_spec [FiniteDimensional K (Poly K r ⧸ I)] (f : Tangent I) (p : Thick K r) :
    p ∈ (tangentEquiv I f).val ↔ ∃ h : base p ∈ I, quo I (part p) = f ⟨base p,h⟩ :=
  mem_graph f p

end HilbertMax.FirstOrder
