import MeshStaircaseFit

/-!
# Approximate order at an interior positive parent

A nonzero horizontal slope produces room below the graph at the anchor.
The Borel trade can then take place in a full lattice neighborhood of the
first missing vertical term.
-/

noncomputable section
open scoped BigOperators
namespace HilbertQuarter.Mesh.Staircase
open Box

variable {U K : Type} [Fintype U] [DecidableEq U] [Field K] {m e n : ℕ}
  (u : U ≃ Fin (m+1))
  {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]

omit [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R] in
private theorem affineHeight_move (g : Point (Fin m) → R) (w : ℕ)
    (a : Point (Fin m)) (fit : Fin m → R) (x : Point (Fin m)) (k : Fin m) (T : ℕ) :
    affineHeight g w a fit x - affineHeight g w a fit (move x k T) = (T : R) * fit k := by
  unfold affineHeight
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (fun i => (((move x k T i : ℕ) : R) - (a i : R)) * fit i)
      (Finset.mem_univ k)]
  have he : (∑ i ∈ Finset.univ.erase k, (((move x k T i : ℕ) : R) - (a i : R)) * fit i) =
      ∑ i ∈ Finset.univ.erase k, ((x i : R) - (a i : R)) * fit i :=
    Finset.sum_congr rfl fun i hi => by simp [move, (Finset.mem_erase.mp hi).1]
  rw [he]
  simp only [move, Function.update_self, Nat.cast_add]
  ring

variable {O : Finset (Idx U e n)}

def realHeight (O : Finset (Idx U e n)) (j : Fin e) (x : Point (Fin m)) : R :=
  height u O j x

/-- An affine fit in a horizontal neighborhood gives Borel ordering when
the anchor has vertical room. A fit at one forward point supplies the
lower vertical margin from the positive slope. -/
theorem positive_parent {j : Fin e} (hO : Down O) (hBorel : Borel K u O)
    (a x : Point (Fin m)) (w W B T : ℕ) (hB : 0 < B) (k : Fin m) (fit : Fin m → R)
    {μ M err : R} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hM : 1 ≤ M) (herr : 0 ≤ err)
    (hfit : ∀ i, 0 ≤ fit i ∧ fit i ≤ M) (hlarge : μ ≤ fit k)
    (hlo : ∀ i, W + 2 * B ≤ x i) (hhi : ∀ i, x i + (W + 2 * B) < n)
    (hcap : height u O j x + (W + 2 * B) < n)
    (hroom : 2 * err + 1 + M * (B : R) ≤ μ * (W : R))
    (hshift : (((W + 2 * B : ℕ) : R)) + 2 * err ≤ (T : R) * μ)
    (hnear : ∀ y : Point (Fin m),
      (∀ i, x i ≤ y i + (W + 2 * B) ∧ y i ≤ x i + (W + 2 * B)) →
      |realHeight u O j y - affineHeight (realHeight u O j) w a fit y| ≤ err)
    (hfar : |realHeight u O j (move x k T) -
      affineHeight (realHeight u O j) w a fit (move x k T)| ≤ err) :
    let τ := 4 * (2 * (err + 1) + M) / (B : R)
    (∀ i, 1 - τ ≤ fit i) ∧ (∀ i i', i < i' → fit i' ≤ fit i + τ) := by
  classical
  let g : Point (Fin m) → R := realHeight u O j
  have hax := hnear x (fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩)
  have hfar0 : 0 ≤ g (move x k T) := Nat.cast_nonneg _
  have hslide := affineHeight_move g w a fit x k T
  have hlarge' := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg T : (0 : R) ≤ T)
  have hz : W + 2 * B ≤ height u O j x := by
    have hz' : (((W + 2 * B : ℕ) : R)) ≤ g x := by
      linarith [(abs_le.mp hax).1, (abs_le.mp hfar).2]
    change (((W + 2 * B : ℕ) : R)) ≤ (height u O j x : R) at hz'
    exact_mod_cast hz'
  let z := height u O j x
  let p : Idx U e n := (j, fun l => Fin.snoc (α := fun _ => Fin n)
    (fun i => ⟨x i, (hhi i).trans_le' (Nat.le_add_right _ _)⟩)
    ⟨z, hcap.trans_le' (Nat.le_add_right _ _)⟩ (u l))
  have hpbase : base u p = x := by funext i; simp [base, p]
  have hplast : last u p = z := by simp [last, p]
  have hlim (l : U) : W + 2 * B ≤ (p.2 l).val ∧ (p.2 l).val + (W + 2 * B) < n := by
    rw [← u.symm_apply_apply l]
    refine Fin.lastCases ?_ (fun i => ?_) (u l)
    · simpa [p] using And.intro hz hcap
    · simpa [p] using And.intro (hlo i) (hhi i)
  have hslab : AffineSlab O p (W + 2 * B) (chartWeights u fit) (chartLevel g w a fit)
      (err + 1) := cubical_affineSlab u hO p (W + 2 * B) w a fit (by
        intro y hy
        exact hnear y (by simpa only [hpbase] using hy))
  have hE : |affineValue (chartWeights u fit) p - chartLevel g w a fit| ≤ err := by
    rw [chart_residual, hpbase, hplast]
    exact hax
  have hwt (l : U) : 0 ≤ chartWeights u fit l ∧ chartWeights u fit l ≤ M := by
    rw [← u.symm_apply_apply l]
    refine Fin.lastCases ?_ (fun i => ?_) (u l)
    · simpa using And.intro (zero_le_one (α := R)) hM
    · simpa using hfit i
  have hpivots : ∃ k₁ k₂, k₁ ≠ k₂ ∧ μ ≤ chartWeights u fit k₁ ∧ μ ≤ chartWeights u fit k₂ := by
    refine ⟨u.symm (Fin.last m), u.symm k.castSucc,
      u.symm.injective.ne (Fin.castSucc_ne_last k).symm, ?_, ?_⟩
    · simpa using hμ₁
    · simpa using hlarge
  have hrooms : err + 1 + err + M * (B : R) ≤ μ * (W : R) := by linarith
  have hord := affineSlab_borel_all hBorel hB hslab hE (by positivity)
    (fun l => (hlim l).1) (fun l => (hlim l).2) hμ hwt hpivots hrooms
  dsimp only
  constructor
  · intro i
    have hh := hord (u.symm i.castSucc) (u.symm (Fin.last m)) (by
      simp)
    simp only [chartWeights_base, chartWeights_last] at hh
    linarith
  · intro i i' hi
    have hh := hord (u.symm i.castSucc) (u.symm i'.castSucc) (by simpa using hi)
    simpa using hh

/-- The center of a parent cube is an admissible horizontal anchor when
the neighborhood and the excluded child-width margins occupy at most
one eighth of its side. The forward comparison uses one quarter of its
side in the nonflat direction. -/
theorem positive_parent_center {j : Fin e} (hO : Down O) (hBorel : Borel K u O)
    (a : Point (Fin m)) (w P W B : ℕ) (hw : 0 < w) (hB : 0 < B)
    (k : Fin m) (fit : Fin m → R)
    {μ M err : R} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hM : 1 ≤ M) (herr : 0 ≤ err)
    (hfit : ∀ i, 0 ≤ fit i ∧ fit i ≤ M) (hlarge : μ ≤ fit k)
    (hfrac : 8 * (W + 2 * B + w) ≤ P) (htrunc : ∀ i, a i + P ≤ n)
    (hcap : height u O j (fun i => a i + P / 2) + (W + 2 * B) < n)
    (hroom : 2 * err + 1 + M * (B : R) ≤ μ * (W : R))
    (hshift : (((W + 2 * B : ℕ) : R)) + 2 * err ≤ (((P / 4 : ℕ) : R)) * μ)
    (hinside : ∀ y : Point (Fin m), (∀ i, a i + w ≤ y i ∧ y i + w < a i + P) →
      |realHeight u O j y - affineHeight (realHeight u O j) w a fit y| ≤ err) :
    let τ := 4 * (2 * (err + 1) + M) / (B : R)
    (∀ i, 1 - τ ≤ fit i) ∧ (∀ i i', i < i' → fit i' ≤ fit i + τ) := by
  let x (i : Fin m) := a i + P / 2
  have hlo (i : Fin m) : W + 2 * B ≤ x i := by dsimp [x]; omega
  have hhi (i : Fin m) : x i + (W + 2 * B) < n := by have := htrunc i; dsimp [x]; omega
  apply positive_parent u hO hBorel a x w W B (P / 4) hB k fit hμ hμ₁ hM herr
    hfit hlarge hlo hhi hcap hroom hshift
  · intro y hy
    apply hinside y
    intro i
    have he := hy i
    dsimp [x] at he
    omega
  · apply hinside
    intro i
    by_cases hi : i = k
    · subst i
      simp only [move, Function.update_self, x]
      omega
    · simp [move, x, hi]
      omega

omit [FloorSemiring R] in
/-- A suffix maximum gives a monotone approximation without increasing
the error, and clamping at one preserves that error. -/
theorem ordered_slopes (fit : Fin m → R) {τ : R} (hτ : 0 ≤ τ)
    (hlower : ∀ i, 1 - τ ≤ fit i)
    (horder : ∀ i j, i < j → fit j ≤ fit i + τ) :
    ∃ out : Fin m → R, Antitone out ∧ ∀ i, 1 ≤ out i ∧ fit i ≤ out i ∧ out i ≤ fit i + τ := by
  let S (i : Fin m) := Finset.univ.filter fun j => i ≤ j
  have hS (i : Fin m) : i ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  let top (i : Fin m) := (S i).sup' ⟨i, hS i⟩ fit
  refine ⟨fun i => max 1 (top i), ?_, fun i => ⟨le_max_left _ _, ?_, ?_⟩⟩
  · intro i j hij
    apply max_le_max le_rfl
    have hsub : S j ⊆ S i := fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans (Finset.mem_filter.mp hl).2⟩
    exact Finset.sup'_mono fit hsub ⟨j, hS j⟩
  · exact (Finset.le_sup' fit (hS i)).trans (le_max_right _ _)
  · refine max_le (by linarith [hlower i]) (Finset.sup'_le _ _ fun j hj => ?_)
    have hij := (Finset.mem_filter.mp hj).2
    rcases hij.eq_or_lt with rfl | hlt
    · linarith
    · exact horder i j hlt

end HilbertQuarter.Mesh.Staircase
