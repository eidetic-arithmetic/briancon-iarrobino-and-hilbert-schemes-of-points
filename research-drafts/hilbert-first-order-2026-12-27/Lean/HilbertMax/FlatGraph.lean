import HilbertMax.Graph

/-!
# Freeness over the dual numbers

For a graph, lift coordinates of the special fiber using a linear
extension of the tangent vector. The lifted coordinates are linear over
the dual numbers, surjective, and have precisely the graph as kernel.
Conversely, a free module over the dual numbers has the property that
the kernel of multiplication by epsilon is its image.
-/

noncomputable section
namespace HilbertMax.FirstOrder
open Module MvPolynomial TrivSqZeroExt
open scoped DualNumber

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {r : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)} {J : Ideal (Thick K r)}

/-- The quotient is free of the specified rank over the dual numbers. -/
def FreeFiber (J : Ideal (Thick K r)) (n : ℕ) : Prop :=
  ∃ q : Thick K r →ₗ[K[ε]] (Fin n → K[ε]), Function.Surjective q ∧
    LinearMap.ker q = J.restrictScalars K[ε]

variable {ι : Type*} (b : (Poly K r ⧸ I) ≃ₗ[K] (ι → K))
    (g : Poly K r →ₗ[K] (Poly K r ⧸ I))

private def liftCoordinates : Thick K r →ₗ[K[ε]] (ι → K[ε]) where
  toFun p i := (b (quo I (base p)) i,b (quo I (part p) - g (base p)) i)
  map_add' := by
    intro p q
    funext i
    apply TrivSqZeroExt.ext
    · change b (quo I (base (p+q))) i = b (quo I (base p)) i + b (quo I (base q)) i
      simp only [map_add,Pi.add_apply]
    change b (quo I (part (p+q)) - g (base (p+q))) i =
      b (quo I (part p) - g (base p)) i + b (quo I (part q) - g (base q)) i
    simp only [part_add,map_add,Pi.add_apply,add_sub_add_comm]
  map_smul' := by
    intro t p
    funext i
    apply TrivSqZeroExt.ext
    · change b (quo I (base (t • p))) i = t.fst * b (quo I (base p)) i
      simp only [base_smul,map_smul,Pi.smul_apply,smul_eq_mul]
    change b (quo I (part (t • p)) - g (base (t • p))) i =
      t.fst * b (quo I (part p) - g (base p)) i + t.snd * b (quo I (base p)) i
    simp only [base_smul,part_smul,map_smul,map_add,map_sub,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring

private theorem liftCoordinates_surjective : Function.Surjective (liftCoordinates b g) := by
  intro x
  obtain ⟨p,hp⟩ := quo_surjective I (b.symm (fun i => (x i).fst))
  obtain ⟨q,hq⟩ := quo_surjective I (b.symm (fun i => (x i).snd) + g p)
  refine ⟨liftPoly p + (ε : K[ε]) • liftPoly q,?_⟩
  funext i
  let z := liftPoly p + (ε : K[ε]) • liftPoly q
  have he : base z = p := by simp [z]
  have ht : part z = q := by simp [z,part_add]
  apply TrivSqZeroExt.ext
  · change b (quo I (base z)) i = _
    rw [he,hp,LinearEquiv.apply_symm_apply]
  change b (quo I (part z) - g (base z)) i = _
  rw [ht,he,hq,add_sub_cancel_right,LinearEquiv.apply_symm_apply]

private theorem liftCoordinates_ker (f : Tangent I) (hg : ∀ x : I, g x.val = f x) :
    LinearMap.ker (liftCoordinates b g) = (graph f).restrictScalars K[ε] := by
  have hz (p : Thick K r) :
      liftCoordinates b g p = 0 ↔ base p ∈ I ∧ quo I (part p) = g (base p) := by
    constructor
    · intro h
      constructor
      · rw [← quo_eq_zero]
        apply b.injective
        rw [map_zero]
        exact funext fun i => congrArg TrivSqZeroExt.fst (congrFun h i)
      rw [← sub_eq_zero]
      apply b.injective
      rw [map_zero]
      exact funext fun i => congrArg TrivSqZeroExt.snd (congrFun h i)
    rintro ⟨h,h'⟩
    funext i
    apply TrivSqZeroExt.ext
    · change b (quo I (base p)) i = 0
      rw [(quo_eq_zero I _).mpr h,map_zero,Pi.zero_apply]
    change b (quo I (part p) - g (base p)) i = 0
    rw [h',sub_self,map_zero,Pi.zero_apply]
  ext p
  change liftCoordinates b g p = 0 ↔ p ∈ graph f
  rw [hz,mem_graph]
  exact ⟨fun ⟨h,he⟩ => ⟨h,he.trans (hg ⟨_,h⟩)⟩,
    fun ⟨h,he⟩ => ⟨h,he.trans (hg ⟨_,h⟩).symm⟩⟩

theorem graph_free [FiniteDimensional K (Poly K r ⧸ I)] (f : Tangent I) :
    FreeFiber (graph f) (lengthK I) := by
  let b := (finBasis K (Poly K r ⧸ I)).equivFun
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (p := I.restrictScalars K) (f.restrictScalars K)
  let e := liftCoordinates b g
  have hk : e.ker = (graph f).restrictScalars K[ε] :=
    liftCoordinates_ker b g f (fun x => LinearMap.congr_fun hg x)
  exact ⟨e,liftCoordinates_surjective b g,hk⟩

end HilbertMax.FirstOrder
