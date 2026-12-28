import MeshSupportBlocks

/-!
# Normalized punctual charts of the local summands

A projected frame generates each summand. Translating the coordinate
operators does not change generation, and commuting nilpotent shifts
annihilate all sufficiently long words.
-/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.MeshSupport
open Module ChartPoints CoordinateChart MatrixChart Monomial Jets ChartRing
attribute [local instance] varType

section Words

variable {F I V : Type} [Field F] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]

omit [Fintype I] in
private theorem word_extract (T : I → Module.End F V) (hc : ∀ i j, Commute (T i) (T j))
    (i : I) (x : V) (w : List I) :
    applyWord T x w = (T i ^ w.count i) (applyWord T x (w.filter fun j => decide (j ≠ i))) := by
  induction w with
  | nil => simp [applyWord]
  | cons j w ih =>
    by_cases hj : j = i
    · subst j
      rw [applyWord, List.count_cons_self, List.filter_cons_of_neg (by simp), pow_succ',
        mul_apply_eq_comp, ih]
    · rw [List.filter_cons_of_pos (p := fun j => decide (j ≠ i)) (a := j) (by simp [hj]),
        List.count_cons_of_ne hj, applyWord, applyWord, ih]
      exact LinearMap.congr_fun ((hc j i).pow_right _).eq _

private theorem word_nilpotent (T : I → Module.End F V) (hc : ∀ i j, Commute (T i) (T j))
    (hnil : ∀ i, IsNilpotent (T i)) :
    ∃ N : ℕ, ∀ x : V, ∀ w : List I, N < w.length → applyWord T x w = 0 := by
  choose q hq using hnil
  refine ⟨∑ i, q i, fun x w hw => ?_⟩
  have hlen : (∑ i, w.count i) = w.length :=
    by simpa using Multiset.sum_count_eq_card (m := (w : Multiset I)) (fun _ _ => Finset.mem_univ _)
  obtain ⟨i, hi⟩ : ∃ i, q i ≤ w.count i := by
    by_contra! hn
    exact hw.not_ge (hlen ▸ Finset.sum_le_sum fun i _ => (hn i).le)
  rw [word_extract T hc i]
  obtain ⟨q', he⟩ := Nat.exists_eq_add_of_le hi
  rw [he, pow_add, hq, zero_mul, LinearMap.zero_apply]

end Words

variable {F V : Type} [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {m e : ℕ}
  (T : Var m → Module.End F V) (v : Fin e → V) (hc : ∀ i j, Commute (T i) (T j))

def projected (p : Point T) (j : Fin e) : block T p := split T hc (v j) p

theorem shifted_generates (hg : Generates T v) (p : Point T) :
    Generates (shift T hc p) (projected T v hc p) := by
  intro M hgen hM
  let projection : V →ₗ[F] block T p := (LinearMap.proj p).comp (split T hc).toLinearMap
  have htop : M.comap projection = ⊤ := by
    apply hg _ hgen
    intro i x hx
    change split T hc (T i x) p ∈ M
    rw [split_intertwines, restrictBlock_add_scalar]
    change shift T hc p i (projection x) + p.val i • projection x ∈ M
    exact M.add_mem (hM i _ hx) (M.smul_mem _ hx)
  apply top_unique
  intro x _
  have he : projection ((split T hc).symm (Pi.single p x)) = x := by simp [projection]
  rw [← he]
  change (split T hc).symm (Pi.single p x) ∈ M.comap projection
  simp [htop]

theorem shifted_ends (p : Point T) :
    Ends (shift T hc p) (projected T v hc p) := by
  obtain ⟨N, hN⟩ := word_nilpotent _ (shift_commute T hc p) (shift_nilpotent T hc p)
  exact ⟨N, fun j w hw => hN _ w hw⟩

/-- On each support summand the same projected frame admits a normalized
punctual chart of its actual length. -/
theorem normalize_block (hg : Generates T v) (p : Point T) :
    ∃ (L : Frame m e) (h : Valid L (finrank F (block T p))),
      let _ := colType L h
      ∃ (x : Cell L → F) (g : block T p ≃ₗ[F] Space L F),
        Normal L (finrank F (block T p)) true (ops L x) (generators L x) ∧
        (∀ i y, g (restrictBlock T hc p i y) = ops L x i (g y) + p.val i • g y) ∧
        ∀ j, g (projected T v hc p j) = generators L x j := by
  obtain ⟨L, h, x, g, hn, hi, hj⟩ := CoordinateChart.normalize _ _ true
    (shift_commute T hc p) (shifted_generates T v hc hg p) rfl
    (fun _ => shifted_ends T v hc p)
  refine ⟨L, h, x, g, hn, ?_, hj⟩
  intro i y
  rw [restrictBlock_add_scalar]
  change g (shift T hc p i y + p.val i • y) = _
  rw [map_add, map_smul, hi]

omit [IsAlgClosed F] [FiniteDimensional F V] in
theorem normal_generates {L : Frame m e} [Finite (Col L)] {n : ℕ}
    {A : Var m → Module.End F (Space L F)} {u : Fin e → Space L F}
    {p : Bool} (h : Normal L n p A u) : Generates A u := by
  intro W hu hW
  have hword (j : Fin e) (w : List (Var m)) : applyWord A (u j) w ∈ W := by
    induction w with
    | nil => exact hu j
    | cons i w ih => exact hW i _ ih
  apply top_unique
  rw [← (basis L F).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← h.2.1 i]
  exact hword _ _

end HilbertQuarter.MeshSupport
