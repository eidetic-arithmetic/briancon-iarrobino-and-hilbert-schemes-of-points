import HilbertProfile.Slide

/-!
# Encoding ideal maps by a constant and two differences

An ideal map is extended arbitrarily to the standard source monomials.
The value at zero and both first differences determine all rows. The
arbitrary extra values cancel the rectangular term in rank-nullity.
-/

noncomputable section

namespace HilbertMax

open Module Finset

variable {K : Type*} [Field K] {U V : Plane}

def planeMaps (K : Type*) [Field K] (U : Plane) (hV : IsLowerSet (↑V : Set (Exp 2))) :
    Submodule K (Exp 2 → Rows K V) where
  carrier := {f | (∀ a ∈ U, f a = 0) ∧ ∀ a, a ∉ U → ∀ d, rowDiff hV d f a = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun a ha => by simp [hf _ ha,hg _ ha],
      fun a ha d => by simp [hf' _ ha,hg' _ ha]⟩
  smul_mem' := by
    rintro t f ⟨hf,hf'⟩
    exact ⟨fun a ha => by simp [hf _ ha], fun a ha d => by simp [hf' _ ha]⟩

abbrev Filled (K : Type*) [Field K] (U : Plane) (hV : IsLowerSet (↑V : Set (Exp 2))) :=
  planeMaps K U hV × Block K U V

variable (hU : IsLowerSet (↑U : Set (Exp 2))) (hV : IsLowerSet (↑V : Set (Exp 2)))

def fill (K : Type*) [Field K] (U : Plane) : Filled K U hV →ₗ[K] (Exp 2 → Rows K V) :=
  (planeMaps K U hV).subtype.comp (LinearMap.fst _ _ _) +
    (extendBlock U V).comp (LinearMap.snd _ _ _)

theorem fill_inside (v : Filled K U hV) (a : U) : fill hV K U v a.val = v.2 a := by
  change v.1.val a.val + extendBlock U V v.2 a.val = _
  rw [v.1.property.1 _ a.property]
  simp [extendBlock]

theorem fill_outside (v : Filled K U hV) {a} (ha : a ∉ U) :
    fill hV K U v a = v.1.val a := by
  change v.1.val a + extendBlock U V v.2 a = _
  simp [extendBlock,ha]

include hU in
theorem fill_diff (v : Filled K U hV) (d a : Exp 2) (ha : a ∉ U) :
    rowDiff hV d (fill hV K U v) a = 0 := by
  have hd : a+d ∉ U := fun h => ha (hU le_self_add h)
  rw [rowDiff_apply, fill_outside _ _ hd, fill_outside _ _ ha, ← rowDiff_apply]
  exact v.1.property.2 a ha d

def recordPair (K : Type*) [Field K] (hU : IsLowerSet (↑U : Set (Exp 2)))
    (hV : IsLowerSet (↑V : Set (Exp 2))) :
    Filled K U hV →ₗ[K] (koszul K U hV).ker × Rows K V where
  toFun v :=
    (⟨(readBlock U V (rowDiff hV (Pi.single 0 1) (fill hV K U v)),
       readBlock U V (rowDiff hV (Pi.single 1 1) (fill hV K U v))),
      first_relation _ _ _ (fun i => fill_diff hU hV v (Pi.single i 1))⟩,
      fill hV K U v 0)
  map_add' := by
    intro v w
    simp
  map_smul' := by
    intro c v
    simp

theorem recordPair_injective (K : Type*) [Field K] :
    Function.Injective (recordPair K hU hV) := by
  rw [injective_iff_map_eq_zero]
  intro v h
  let f := fill hV K U v
  have h0 : f 0 = 0 := congrArg Prod.snd h
  have hh := congrArg (fun p => p.1.val) h
  have hd (i : Fin 2) : readBlock U V (rowDiff hV (Pi.single i 1) f) = 0 := by
    fin_cases i
    · exact congrArg Prod.fst hh
    · exact congrArg Prod.snd hh
  have hf : f = 0 := by
    apply rowDiff_unique hV _ h0
    intro i
    rw [← extend_read (fill_diff hU hV v (Pi.single i 1)),hd,map_zero]
  apply Prod.ext
  · apply Subtype.ext
    funext a
    by_cases ha : a ∈ U
    · exact v.1.property.1 a ha
    rw [← fill_outside hV v ha]
    exact congrFun hf a
  funext a
  rw [← fill_inside hV v a]
  exact congrFun hf a.val

theorem planeMaps_finite (K : Type*) [Field K] (hU : IsLowerSet (↑U : Set (Exp 2)))
    (hV : IsLowerSet (↑V : Set (Exp 2))) : FiniteDimensional K (planeMaps K U hV) := by
  let L := (recordPair K hU hV).comp (LinearMap.inl K _ _)
  exact FiniteDimensional.of_injective L
    ((recordPair_injective hU hV K).comp (fun _ _ h => congrArg Prod.fst h))

include hU in
theorem planeMaps_bound (K : Type*) [Field K] (C : Plane) (hc : C ⊆ U)
    {d : Exp 2} (hd : d ∉ V) (hk : ∀ a ∈ C, a+d ∈ U) :
    finrank K (planeMaps K U hV) + C.card ≤ U.card + V.card := by
  have := planeMaps_finite K hU hV
  have h₁ := LinearMap.finrank_le_finrank_of_injective (recordPair_injective hU hV K)
  have h₂ := (koszul K U hV).finrank_range_add_finrank_ker
  have h₃ := (koszul K U hV).range.finrank_quotient_add_finrank
  have h₄ := residual_bound K hU hV C hc hd hk
  have hv : finrank K (Rows K V) = V.card := by simp [Rows]
  rw [finrank_prod,finrank_prod,hv] at h₁
  rw [finrank_prod] at h₂
  omega

end HilbertMax
