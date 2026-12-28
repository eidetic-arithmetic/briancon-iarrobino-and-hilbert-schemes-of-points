import MeshCentralLabels
import MeshLabelData
import MeshBadCells
import MeshFlatCells
import MeshStaircaseFit

/-! # Selecting and fitting one central mesh level -/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped BigOperators
local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p
open Box Sample Branch Staircase

variable {U : Type} [Fintype U] [DecidableEq U] {m e n : ℕ}
  {s : Finset (Idx U e n)} {u : U ≃ Fin (m + 1)} {k j w : ℕ}

structure CentralReady (u : U ≃ Fin (m + 1)) (s : Finset (Idx U e n))
    (g : Point (Fin m) → ℕ) (k j w : ℕ) where
  layout : CentralLayout u s k j w
  children_ge : 5 ≤ k
  radius : ℕ
  radius_width : radius ≤ w
  radius_root : ∀ i, radius ≤ layout.root i
  hg : Antitone g
  bracket : ∀ x : s,
    last u x.val < g (fun i => base u x.val i - radius) + radius ∧
    g (fun i => base u x.val i + radius) ≤ last u x.val + radius
  good : Parent m k j → Prop
  fit : Parent m k j → Fin m → ℝ
  bound : ℝ
  err : ℝ
  fit_bounds : ∀ p i, 0 ≤ fit p i ∧ fit p i ≤ bound
  approx : ∀ p, good p → ∀ x : Point (Fin m),
    (∀ i, layout.parentOrigin p i + w ≤ x i ∧ x i + w < layout.parentOrigin p i + k * w) →
      |(g x : ℝ) - affineHeight (fun y => (g y : ℝ)) w (layout.parentOrigin p) (fit p) x| ≤ err

namespace CentralReady
variable {g : Point (Fin m) → ℕ} (T : CentralReady u s g k j w)

def cells : Cells (CentralLabel m k j) s := T.layout.cells (fun p => ¬ T.good p)
def badGrid : Finset (Digit (Fin m) (k ^ (j + 1))) := discardedGrid (fun p => ¬ T.good p)
def small (μ : ℝ) (p : Parent m k j) : Prop := ∀ i, T.fit p i < μ
def level (p : Parent m k j) : ℝ :=
  chartLevel (fun y => (g y : ℝ)) w (T.layout.parentOrigin p) (T.fit p)
def stripRadius (M : ℝ) : ℝ := T.err + T.radius + (m : ℝ) * (T.radius * M)

omit [Fintype U] [DecidableEq U] in
theorem nonflat_direction {μ : ℝ} {p : Parent m k j} (h : ¬ T.small μ p) :
    ∃ i, μ ≤ T.fit p i := by
  unfold small at h
  push Not at h
  exact h

omit [Fintype U] [DecidableEq U] in
theorem owner_core {p : Parent m k j} {x : s} (hx : T.cells.owner x = (p, none)) :
    T.layout.parent x = p ∧ T.good p ∧ ¬ expandedBoundary (T.layout.localDigit x) := by
  have hp : T.layout.parent x = p := congrArg Prod.fst hx
  have hq : childLabel (¬ T.good (T.layout.parent x)) (T.layout.localDigit x) = none :=
    congrArg Prod.snd hx
  obtain ⟨hh, hb⟩ := (childLabel_none (T.layout.localDigit x)).mp hq
  exact ⟨hp, hp ▸ not_not.mp hh, hb⟩

omit [Fintype U] [DecidableEq U] in
theorem owner_child {p : Parent m k j} {d : DigitCell m k} {x : s}
    (hx : T.cells.owner x = (p, some d)) :
    T.layout.parent x = p ∧ T.layout.localDigit x = d ∧ (¬ T.good p ∨ expandedBoundary d) := by
  have hp : T.layout.parent x = p := congrArg Prod.fst hx
  have hq : childLabel (¬ T.good (T.layout.parent x)) (T.layout.localDigit x) = some d :=
    congrArg Prod.snd hx
  obtain ⟨hb, hd⟩ := (childLabel_some (T.layout.localDigit x) d).mp hq
  exact ⟨hp, hd, hp ▸ hb⟩

omit [Fintype U] [DecidableEq U] in
theorem core_bounds {p : Parent m k j} {x : s} (hx : T.cells.owner x = (p, none)) (i : Fin m) :
    T.layout.coreOrigin p i ≤ base u x.val i ∧
      base u x.val i < T.layout.coreOrigin p i + CentralLayout.coreWidth k w := by
  obtain ⟨hp, _, hb⟩ := T.owner_core hx
  have hk := T.children_ge
  simpa only [hp] using T.layout.core_box (by omega : 4 ≤ k) x hb i

omit [DecidableEq U] in
theorem core_strip {p : Parent m k j} {x : s} (hx : T.cells.owner x = (p, none))
    {M : ℝ} (hM : ∀ i, T.fit p i ≤ M) :
    |affineValue (chartWeights u (T.fit p)) x.val - T.level p| ≤ T.stripRadius M := by
  obtain ⟨hp, hgood, hb⟩ := T.owner_core hx
  have hbox i := T.layout.local_box x i
  rw [hp] at hbox
  obtain ⟨hl, hr⟩ := child_rounding_inside (T.layout.parentOrigin p) (base u x.val)
    (T.layout.localDigit x) hb T.radius_width hbox
  obtain ⟨hlo, hhi⟩ := T.bracket x
  rw [level, chart_residual]
  apply bracket_weight_strip (fun y => (g y : ℝ)) w (T.layout.parentOrigin p) (T.fit p)
    (fun i => ⟨(T.fit_bounds p i).1, hM i⟩) (base u x.val) T.radius (last u x.val)
  · exact_mod_cast hlo.le
  · exact_mod_cast hhi
  · exact T.approx p hgood _ hl
  · exact T.approx p hgood _ hr

omit [Fintype U] [DecidableEq U] in
theorem reference_fit (p : Parent m k j) (hp : T.good p) :
    |(g (T.layout.coreOrigin p) : ℝ) -
      affineHeight (fun y => (g y : ℝ)) w (T.layout.parentOrigin p) (T.fit p)
        (T.layout.coreOrigin p)| ≤ T.err := by
  refine T.approx p hp _ (fun i => ?_)
  have hkw : 5 * w ≤ k * w := Nat.mul_le_mul_right _ T.children_ge
  have hw := T.layout.posWidth
  unfold CentralLayout.coreOrigin
  omega

end CentralReady
end HilbertQuarter.Mesh
