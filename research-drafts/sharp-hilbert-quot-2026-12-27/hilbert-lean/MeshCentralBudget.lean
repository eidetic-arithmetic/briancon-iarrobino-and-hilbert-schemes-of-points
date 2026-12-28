import MeshCentralCapacity
import MeshCentralSelect

/-! # Combining central prices while preserving the joint positive mass -/

noncomputable section
namespace HilbertQuarter.Mesh.CentralReady
open scoped Classical BigOperators
open Branch

variable {U : Type} [Fintype U] [DecidableEq U] {m e n k j w : ℕ}
  {s : Finset (Box.Idx U e n)} {u : U ≃ Fin (m + 1)}
  {g : Point (Fin m) → ℕ} (T : CentralReady u s g k j w)

def badIndexEquiv (m k j : ℕ) :
    (Parent m k j × DigitCell m k) ≃ Digit (Fin m) (k ^ (j + 1)) :=
  ((Equiv.prodComm (Parent m k j) (DigitCell m k)).trans
    (Fin.snocEquiv (fun _ : Fin (j + 1) => DigitCell m k))).trans (pathEquiv k (j + 1))

omit [Fintype U] [DecidableEq U] in
theorem badIndex_equiv_apply (p : Parent m k j) (d : DigitCell m k) :
    badIndexEquiv m k j (p, d) = T.badIndex p d := rfl

omit [Fintype U] [DecidableEq U] in
theorem badIndex_mem_iff (p : Parent m k j) (d : DigitCell m k) :
    T.badIndex p d ∈ T.badGrid ↔ ¬ T.good p ∨ expandedBoundary d := by
  simp [badGrid, discardedGrid, badIndex]

omit [DecidableEq U] in
theorem bad_sum (D : ∀ l, T.cells.LabelData l) {H β : ℝ}
    (hH : ∀ x y, T.badBase ≤ x → T.badBase ≤ y → (g x : ℝ) - g y ≤ H)
    (hβ : (T.badGrid.card : ℝ) ≤ ((k : ℝ) ^ (j + 1)) ^ m * β)
    (hD : ∀ p d, (D (p, some d)).cost ≤ centralFactor m * (w : ℝ) ^ m *
        Real.sqrt (1 + (badWidth g T.badBase w T.radius (T.badIndex p d) : ℝ) / w))
    (hzero : ∀ p d, ¬ (¬ T.good p ∨ expandedBoundary d) → (D (p, some d)).cost = 0) :
    (∑ p, ∑ d, (D (p, some d)).cost) ≤ centralFactor m * ((k : ℝ) ^ (j + 1) * w) ^ m *
      Real.sqrt β * Real.sqrt
        (β * (1 + (2 * T.radius + 1) / w) + m * ((3 * H) / (k : ℝ) ^ (j + 1)) / w) := by
  let E := badIndexEquiv m k j
  let F (a : Digit (Fin m) (k ^ (j + 1))) : ℝ :=
    (D ((E.symm a).1, some (E.symm a).2)).cost
  have hF (p : Parent m k j) (d : DigitCell m k) : F (T.badIndex p d) = (D (p, some d)).cost := by
    rw [← T.badIndex_equiv_apply]
    change (D ((E.symm (E (p, d))).1, some (E.symm (E (p, d))).2)).cost = _
    rw [E.symm_apply_apply]
  have hsum : (∑ p, ∑ d, (D (p, some d)).cost) = ∑ a ∈ T.badGrid, F a := by
    rw [← Fintype.sum_prod_type (fun x : Parent m k j × DigitCell m k => (D (x.1, some x.2)).cost)]
    calc
      _ = ∑ a : Digit (Fin m) (k ^ (j + 1)), F a := Fintype.sum_equiv E _ _ fun x => by
        obtain ⟨p, d⟩ := x
        exact (hF p d).symm
      _ = _ := (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
        obtain ⟨⟨p, d⟩, rfl⟩ := E.surjective a
        change F (badIndexEquiv m k j (p, d)) = 0
        rw [T.badIndex_equiv_apply, hF]
        exact hzero p d (fun h => ha (T.badIndex_mem p d h))).symm
  rw [hsum]
  have kpos : 0 < k := T.layout.posChildren
  have hf : Antitone (fun x => (g x : ℝ)) := fun x y h => by
    change (g y : ℝ) ≤ g x
    exact_mod_cast T.hg h
  have hp (a : Digit (Fin m) (k ^ (j + 1))) : F a ≤ centralFactor m * (w : ℝ) ^ m *
      Real.sqrt (1 + (badWidth g T.badBase w T.radius a : ℝ) / w) := by
    obtain ⟨⟨p,d⟩,rfl⟩ := E.surjective a
    change F (badIndexEquiv m k j (p,d)) ≤ _
    rw [T.badIndex_equiv_apply, hF]
    exact hD p d
  have h := sum_bad_grid_price_scaled (pow_pos kpos (j + 1)) T.layout.posWidth
    (fun x => (g x : ℝ)) hf T.badBase 3 hH
    (C := centralFactor m) (β := β) (by unfold centralFactor rectangleFactor; positivity)
    (R := (2 * T.radius + 1 : ℝ)) (by positivity) T.badGrid
    (badWidth g T.badBase w T.radius) F (by simpa [Digit] using hβ)
    (fun a _ => (badWidth_le g T.hg T.badBase w T.radius a).2) fun a _ => by
      simpa only [Fintype.card_fin] using hp a
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

omit [DecidableEq U] in
theorem flat_sum (D : ∀ l, T.cells.LabelData l) (μ : ℝ) (R : ℕ)
    (hD : ∀ p, T.good p → T.small μ p → (D (p, none)).cost ≤
      centralFactor m * ((k * w : ℕ) : ℝ) ^ m * (((2 * R + 1 : ℕ) : ℝ) / (k * w : ℕ))) :
    (∑ p, if T.good p ∧ T.small μ p then (D (p, none)).cost else 0) ≤
      centralFactor m * ((k : ℝ) ^ (j + 1) * w) ^ m * (((2 * R + 1 : ℕ) : ℝ) / (k * w : ℕ)) := by
  let L := ((k * w : ℕ) : ℝ)
  let A := (((2 * R + 1 : ℕ) : ℝ) / (k * w : ℕ))
  have hcoef : 0 ≤ centralFactor m * L ^ m * A := by dsimp [centralFactor, rectangleFactor, L, A]; positivity
  have hcard : (Fintype.card (Parent m k j) : ℝ) = ((k : ℝ) ^ j) ^ m := by
    simp [Parent, Digit, ← pow_mul, Nat.mul_comm]
  calc
    _ ≤ ∑ _ : Parent m k j, centralFactor m * L ^ m * A := by
      apply Finset.sum_le_sum
      intro p _
      split
      · rename_i h
        exact hD p h.1 h.2
      · exact hcoef
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
      simp only [L, A, Nat.cast_mul, pow_succ', mul_pow]
      ring

def positiveLabel (μ : ℝ) (l : CentralLabel m k j) : Prop :=
  l.2 = none ∧ T.good l.1 ∧ ¬ T.small μ l.1

def positiveMass (D : ∀ l, T.cells.LabelData l) (μ : ℝ) : ℝ :=
  let A := T.cells.assemble D
  mass A.slopes A.side (Finset.univ.filter fun i => T.positiveLabel μ i.1)

omit [DecidableEq U] in
theorem complete_mass (D : ∀ l, T.cells.LabelData l) (μ : ℝ)
    (hzero : ∀ p, ¬ T.good p → (D (p, none)).cost = 0) :
    let A := T.cells.assemble D
    mass A.slopes A.side Finset.univ ≤ T.positiveMass D μ +
      (∑ p, if T.good p ∧ T.small μ p then (D (p, none)).cost else 0) +
        ∑ p, ∑ d, (D (p, some d)).cost := by
  intro A
  let group (i : Keys A.copies) : Option (CentralLabel m k j) :=
    if T.positiveLabel μ i.1 then none else some i.1
  have h₀ : mass A.slopes A.side (Finset.univ.filter fun i => group i = none) =
      T.positiveMass D μ := by
    unfold positiveMass
    dsimp only
    congr 1
    ext i
    by_cases hi : T.positiveLabel μ i.1 <;> simp [group, hi]
  have h₁ (l : CentralLabel m k j) :
      mass A.slopes A.side (Finset.univ.filter fun i => group i = some l) =
        if T.positiveLabel μ l then 0 else (D l).cost := by
    by_cases hl : T.positiveLabel μ l
    · have he : (Finset.univ.filter fun i => group i = some l) = ∅ := by
        ext i
        by_cases hi : T.positiveLabel μ i.1
        · simp [group, hi]
        · have hne : i.1 ≠ l := fun he => hi (he.symm ▸ hl)
          simp [group, hi, hne]
      rw [he]
      simp [hl, mass, sqMass]
    · have he : (Finset.univ.filter fun i => group i = some l) =
          (Finset.univ.filter fun i => i.1 = l) := by
        ext i
        by_cases hi : T.positiveLabel μ i.1
        · have hne : i.1 ≠ l := fun he => hl (he ▸ hi)
          simp [group, hi, hne]
        · simp [group, hi]
      rw [he, ite_eq_right hl]
      exact mass_reindex _ _ _ (T.cells.labelKeys D l) _ _ (fun _ => rfl) (fun _ => rfl)
  have hs (p : Parent m k j) :
      (if T.positiveLabel μ (p, none) then 0 else (D (p, none)).cost) =
        if T.good p ∧ T.small μ p then (D (p, none)).cost else 0 := by
    by_cases hp : T.good p
    · by_cases hsmall : T.small μ p <;> simp [positiveLabel, hp, hsmall]
    · simp [positiveLabel, hp, hzero p hp]
  have ht := triangle A.slopes A.side Finset.univ group
  rw [Fintype.sum_option, h₀] at ht
  simp_rw [h₁] at ht
  rw [Fintype.sum_prod_type] at ht
  simp_rw [Fintype.sum_option, hs] at ht
  simp only [positiveLabel, reduceCtorEq, false_and, ite_false, Finset.sum_add_distrib] at ht
  linarith

abbrev PositiveParents (μ : ℝ) := {p : Parent m k j // T.good p ∧ ¬ T.small μ p}

def positivePlanMass {μ : ℝ}
    (F : ∀ p : T.PositiveParents μ, T.cells.LabelData (p.val, none)) : ℝ :=
  mass (fun i : Keys (fun p => (F p).copies) => (F i.1).slopes i.2)
    (fun i => (F i.1).side i.2) Finset.univ

def positiveKeys (D : ∀ l, T.cells.LabelData l) (μ : ℝ) :
    Keys (fun p : T.PositiveParents μ => (D (p.val, none)).copies) ≃
      (Finset.univ.filter (fun i : Keys (T.cells.assemble D).copies => T.positiveLabel μ i.1) : Finset _) where
  toFun i := ⟨⟨(i.1.val, none), i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, i.1.property⟩⟩
  invFun i := by
    obtain ⟨⟨⟨p,d⟩,ι⟩,hι⟩ := i
    have h := (Finset.mem_filter.mp hι).2
    obtain ⟨rfl, hp⟩ := h
    exact ⟨⟨p,hp⟩,ι⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨p,d⟩,ι⟩,hι⟩
    have h := (Finset.mem_filter.mp hι).2.1
    change d = none at h
    subst d
    rfl

omit [DecidableEq U] in
theorem positiveMass_eq (D : ∀ l, T.cells.LabelData l) {μ : ℝ}
    (F : ∀ p : T.PositiveParents μ, T.cells.LabelData (p.val, none))
    (hD : ∀ p : T.PositiveParents μ, D (p.val, none) = F p) :
    T.positiveMass D μ = T.positivePlanMass F := by
  have h : (fun p : T.PositiveParents μ => D (p.val, none)) = F := funext hD
  rw [← h]
  exact mass_reindex _ _ _ (T.positiveKeys D μ) _ _ (fun _ => rfl) (fun _ => rfl)

/-- The central assembly preserves the cost of an arbitrary jointly assigned
positive plan, including interactions between different positive labels. -/
theorem central_data (hm : 2 ≤ m) (μ : ℝ) (R : ℕ)
    (hR : T.stripRadius μ + T.err + (m : ℝ) * (((k * w : ℕ) : ℝ) * μ) ≤ R)
    (hthin : 2 * R + 1 ≤ k * w)
    {H β : ℝ}
    (hH : ∀ x y, T.badBase ≤ x → T.badBase ≤ y → (g x : ℝ) - g y ≤ H)
    (hβ : (T.badGrid.card : ℝ) ≤ ((k : ℝ) ^ (j + 1)) ^ m * β)
    (F : ∀ p : T.PositiveParents μ, T.cells.LabelData (p.val, none)) :
    ∃ A : T.cells.Data, mass A.slopes A.side Finset.univ ≤ T.positivePlanMass F +
      centralFactor m * ((k : ℝ) ^ (j + 1) * w) ^ m *
        ((2 * R + 1 : ℕ) / ((k * w : ℕ) : ℝ)) +
      centralFactor m * ((k : ℝ) ^ (j + 1) * w) ^ m * Real.sqrt β *
        Real.sqrt (β * (1 + (2 * T.radius + 1) / w) + m * ((3 * H) / (k : ℝ) ^ (j + 1)) / w) := by
  obtain ⟨D, hbad, hflat, hzero, hcore, hpos⟩ :=
    T.complete_labels hm μ R hR hthin (fun p hp hs => F ⟨p,hp,hs⟩)
  have hpositive := T.positiveMass_eq D F (fun p => hpos p p.property.1 p.property.2)
  refine ⟨T.cells.assemble D, (T.complete_mass D μ hcore).trans ?_⟩
  rw [hpositive]
  exact add_le_add (add_le_add le_rfl (T.flat_sum D μ R hflat)) (T.bad_sum D hH hβ hbad hzero)

end HilbertQuarter.Mesh.CentralReady
