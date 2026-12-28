import SubspaceCost

/-!
# Recovering coefficients from a kernel

A surjection is defined over the same field as its kernel if the
distinguished quotient basis has lifts defined over that field.
-/
noncomputable section
namespace HilbertQuarter.Plucker
open Matrix Module
variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [Fintype J]

def columns (z : J → I → L) : Matrix I J L := Matrix.of fun i j => z j i

theorem section_of_columns (R : (I → L) →ₗ[L] (J → L)) (z : J → I → L)
    (h : ∀ j, R (z j) = Pi.basisFun L J j) (x : J → L) :
    R (columns z *ᵥ x) = x := by
  classical
  suffices he : R.comp (columns z).mulVecLin = LinearMap.id from LinearMap.congr_fun he x
  apply (Pi.basisFun L J).ext
  intro j
  rw [LinearMap.comp_apply,mulVecLin_apply,Pi.basisFun_apply,mulVec_single_one,
    LinearMap.id_apply,← Pi.basisFun_apply]
  exact h j

theorem codim [Fintype I] (R : (I → L) →ₗ[L] (J → L)) (z : J → I → L)
    (h : ∀ j, R (z j) = Pi.basisFun L J j) :
    Fintype.card J + finrank L (LinearMap.ker R) = Fintype.card I := by
  have hs : Function.Surjective R := fun v => ⟨_,section_of_columns R z h v⟩
  have he := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,finrank_pi] at he
  exact he

theorem descend (E : IntermediateField K L) (R : (I → L) →ₗ[L] (J → L))
    (z : J → I → L) (h : ∀ j, R (z j) = Pi.basisFun L J j)
    (hk : Defined E (LinearMap.ker R)) (hz : ∀ j i, z j i ∈ E)
    (f : L →ₗ[E] L) (x : I → L) : f ∘ (R x) = R (f ∘ x) := by
  have hm : x - columns z *ᵥ R x ∈ LinearMap.ker R := by
    rw [LinearMap.mem_ker,map_sub,section_of_columns R z h,sub_self]
  have eq := LinearMap.mem_ker.mp (hk f _ hm)
  have ht : f ∘ (x - columns z *ᵥ R x) = f ∘ x - columns z *ᵥ (f ∘ R x) := by
    rw [← commute_matrix (X := columns z) (fun i j => hz j i) f]
    funext i
    simp
  rw [ht,map_sub,section_of_columns R z h,sub_eq_zero] at eq
  exact eq.symm

theorem read_mem (E : IntermediateField K L) (R : (I → L) →ₗ[L] (J → L))
    (z : J → I → L) (h : ∀ j, R (z j) = Pi.basisFun L J j)
    (hk : Defined E (LinearMap.ker R)) (hz : ∀ j i, z j i ∈ E)
    (x : I → L) (hx : ∀ i, x i ∈ E) (j : J) : R x j ∈ E := by
  apply (scalar_mem E _).mpr
  intro f
  have hf : f ∘ x = f 1 • x := by
    funext i
    exact ((scalar_mem E _).mp (hx i) f).trans (mul_comm _ _)
  have he := descend E R z h hk hz f x
  rw [hf,map_smul] at he
  exact (congrFun he j).trans (mul_comm _ _)

end HilbertQuarter.Plucker
