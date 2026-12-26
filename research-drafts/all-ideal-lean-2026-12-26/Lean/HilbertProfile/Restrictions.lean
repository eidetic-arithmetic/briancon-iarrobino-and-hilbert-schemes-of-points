import HilbertProfile.Hull

/-!
# Predecessor restrictions (Paper 32, Lemma 2.1)

Project each slice of an arrow onto the linear subspace of maps
vanishing on the predecessor ideal. If all projections vanish, induction
on the source degree shows that the unprojected maps vanish as well.
This realizes the bound by one injective linear map.
-/

noncomputable section

namespace HilbertMax

open Module Finset

variable {m : ℕ} {D : Finset (Exp (m+2))} {K : Type*} [Field K]

def restrictSlice (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (a b : Exp m) :
    arrows K D →ₗ[K] planeMaps K (planeSlice D a) (planeSlice_lower hl b) where
  toFun c := ⟨fun x y => c.val (Fin.append a x) (Fin.append b y.val), by
    refine ⟨fun x hx => ?_, fun x hx d => ?_⟩
    · funext y
      exact c.property.1 _ _ (mem_planeSlice.mp hx)
    rw [rowDiff_apply, sub_eq_zero]
    funext y
    let z := (0 : Exp m)
    have h := c.property.2.2 (Fin.append a x) (Fin.append b y.val) (Fin.append z d)
      (fun ha => hx (mem_planeSlice.mpr ha)) (mem_planeSlice.mp y.property)
    have hz : z ≤ b := bot_le
    rw [← append_add, ← append_sub] at h
    simp only [z,add_zero,tsub_zero] at h
    by_cases hd : d ≤ y.val
    · rw [ite_eq_left (append_le.mpr ⟨hz,hd⟩)] at h
      rw [translate_apply _ d _ _ hd]
      exact h
    rw [ite_eq_right (fun he => hd (append_le.mp he).2)] at h
    rw [translate_miss _ d _ _ hd]
    exact h⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev restricted (K : Type*) [Field K] (hl : IsLowerSet (↑D : Set (Exp (m+2))))
    (a b : Exp m) := cutMaps K (planeSlice D a) (planeSlice_lower hl b) (prior D a)

theorem predecessor_zero (hl : IsLowerSet (↑D : Set (Exp (m+2)))) (a b : Exp m)
    (c : arrows K D) (h : ∀ x, deg x < deg a → ∀ g y, c.val (Fin.append x g) y = 0) :
    restrictSlice hl a b c ∈ restricted K hl a b := by
  intro g hg
  obtain ⟨x,i,rfl,hg⟩ := hg
  funext v
  change c.val (Fin.append (x + Pi.single i 1) g) (Fin.append b v.val) = 0
  rw [append_left_step, c.property.2.2 _ _ _ (fun ha => hg (mem_planeSlice.mpr ha))
    (mem_planeSlice.mp v.property)]
  simp [h x (by simp)]

theorem predecessor_trivial {a : Exp m} (ha : a ∉ enlarged (baseSet D)) :
    ∀ g, g ∈ prior D a := by
  rw [enlarged_mem] at ha
  push Not at ha
  obtain ⟨x,i,he,hx⟩ := ha
  exact fun g => ⟨x,i,he,fun h => hx (mem_baseSet.mpr ⟨g,h⟩)⟩

theorem predecessor_bound (K : Type*) [Field K] (hl : IsLowerSet (↑D : Set (Exp (m+2)))) :
    finrank K (arrows K D) ≤ ∑ a ∈ enlarged (baseSet D), ∑ b ∈ baseSet D,
      finrank K (restricted K hl a b) := by
  let E := enlarged (baseSet D)
  let S := baseSet D
  have (a b : Exp m) : FiniteDimensional K (planeMaps K (planeSlice D a)
      (planeSlice_lower hl b)) := planeMaps_finite _ (planeSlice_lower hl a) _
  choose P hP using fun a b => LinearMap.exists_extend (p := restricted K hl a b) (V' := ↥(restricted K hl a b))
    (LinearMap.id : restricted K hl a b →ₗ[K] restricted K hl a b)
  let L : arrows K D →ₗ[K] (∀ a : E, ∀ b : S, restricted K hl a.val b.val) :=
    LinearMap.pi fun a => LinearMap.pi fun b =>
      (P a.val b.val).comp (restrictSlice hl a.val b.val)
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hh (a : Exp m) : ∀ g y, c.val (Fin.append a g) y = 0 := by
      induction a using WellFounded.induction (measure deg).wf with
      | h a ih =>
        intro g y
        by_cases hy : y ∈ D
        · let b := front m 2 y
          let z := back m 2 y
          have hz : Fin.append b z = y := append_parts _ _ _
          have hv : z ∈ planeSlice D b := mem_planeSlice.mpr (hz.symm ▸ hy)
          let v : planeSlice D b := ⟨z,hv⟩
          have hr := predecessor_zero hl a b c ih
          rw [← hz]
          by_cases ha : a ∈ E
          · have hb : b ∈ S := mem_baseSet.mpr ⟨z,hv⟩
            have he : P a b (restrictSlice hl a b c) = 0 :=
              congrFun (congrFun hc ⟨a,ha⟩) ⟨b,hb⟩
            have he' := LinearMap.congr_fun (hP a b) ⟨_,hr⟩
            have hm : (⟨_,hr⟩ : restricted K hl a b) = 0 := he'.symm.trans he
            exact congrArg (fun f : restricted K hl a b => f.val.val g v) hm
          exact congrFun (hr g (predecessor_trivial ha g)) v
        exact c.property.2.1 _ _ hy
    apply Subtype.ext
    funext x y
    change c.val x y = 0
    simpa only [append_parts] using hh (front m 2 x) (back m 2 x) y
  have h := LinearMap.finrank_le_finrank_of_injective hi
  have hfin (a : E) (b : S) : FiniteDimensional K (restricted K hl a.val b.val) := inferInstance
  have hx (a : E) : Free K (∀ b : S, restricted K hl a.val b.val) := Free.of_divisionRing K (∀ b : S, restricted K hl a.val b.val)
  have hy (a : E) (b : S) : Free K (restricted K hl a.val b.val) := Free.of_divisionRing K (restricted K hl a.val b.val)
  rw [finrank_pi_fintype] at h
  simp only [finrank_pi_fintype] at h
  rw [← Finset.sum_attach]
  apply h.trans
  apply sum_le_sum
  intro a _
  rw [← Finset.sum_attach (baseSet D)]
  exact le_rfl

end HilbertMax
