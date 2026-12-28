import MeshTiling
import MeshCells
import MeshStaircase

/-! # Labels for exceptional children, rims, and stable interiors -/

noncomputable section
namespace HilbertQuarter.Mesh
open scoped Classical BigOperators
open Box Staircase

abbrev Parent (m k j : ℕ) := Fin j → Digit (Fin m) k
abbrev DigitCell (m k : ℕ) := Digit (Fin m) k
abbrev CentralLabel (m k j : ℕ) := Parent m k j × Option (DigitCell m k)

section Label
variable {m k : ℕ}

def childRank (d : DigitCell m k) : ℕ := ∑ i, (d i : ℕ)

theorem childRank_lt (d : DigitCell m k) : childRank d < m * k + 1 := by
  have h : childRank d ≤ m * k := calc
    _ ≤ ∑ _ : Fin m, k := Finset.sum_le_sum fun i _ => (d i).isLt.le
    _ = _ := by simp
  omega

theorem childRank_mono {d d' : DigitCell m k} (h : d ≤ d') : childRank d ≤ childRank d' :=
  Finset.sum_le_sum fun i _ => h i

theorem childRank_eq {d d' : DigitCell m k} (h : d ≤ d') (he : childRank d = childRank d') :
    d = d' := by
  funext i
  apply Fin.ext
  exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => (d j : ℕ))
    (g := fun j => (d' j : ℕ)) (fun j _ => h j)).mp he i (Finset.mem_univ i)

def early (d : DigitCell m k) : Prop := ∃ i, (d i : ℕ) < 2
def late (d : DigitCell m k) : Prop := ∃ i, k ≤ (d i : ℕ) + 2

def childPhase (d : DigitCell m k) : ℕ :=
  if early d then 0 else if late d then 2 else 1

theorem childPhase_eq_one (d : DigitCell m k) : childPhase d = 1 ↔ ¬ expandedBoundary d := by
  have he : expandedBoundary d ↔ early d ∨ late d := exists_or
  by_cases hl : early d <;> by_cases hr : late d <;> simp [childPhase, he, hl, hr]

theorem childPhase_mono {d d' : DigitCell m k} (h : d ≤ d') : childPhase d ≤ childPhase d' := by
  have hl : early d' → early d := fun ⟨i, hi⟩ => ⟨i, (show (d i : ℕ) ≤ (d' i : ℕ) from h i).trans_lt hi⟩
  have hr : late d → late d' := fun ⟨i, hi⟩ => ⟨i, hi.trans (Nat.add_le_add_right (h i) 2)⟩
  by_cases h₁ : early d
  · simp [childPhase, h₁]
  have h₁' : ¬ early d' := fun h' => h₁ (hl h')
  by_cases h₂ : late d
  · simp [childPhase, h₁, h₁', h₂, hr h₂]
  simp only [childPhase, h₁, h₁', h₂, ite_false]
  split <;> omega

def childLabel (bad : Prop) (d : DigitCell m k) : Option (DigitCell m k) :=
  if bad ∨ expandedBoundary d then some d else none

def childCode (bad : Prop) (d : DigitCell m k) : ℕ :=
  if bad then childRank d else
    (m * k + 1) * childPhase d + if childPhase d = 1 then 0 else childRank d

private theorem divided_childCode (bad : Prop) (hd : ¬ bad) (d : DigitCell m k) :
    childCode bad d / (m * k + 1) = childPhase d := by
  have hpos : 0 < m * k + 1 := Nat.succ_pos _
  have hv : (if childPhase d = 1 then 0 else childRank d) < m * k + 1 := by
    split
    · exact hpos
    · exact childRank_lt d
  rw [childCode, ite_eq_right hd, Nat.mul_add_div hpos, Nat.div_eq_of_lt hv, Nat.add_zero]

theorem childCode_mono (bad : Prop) {d d' : DigitCell m k} (h : d ≤ d') :
    childCode bad d ≤ childCode bad d' := by
  by_cases hd : bad
  · simpa [childCode, hd] using childRank_mono h
  simp only [childCode, hd, ite_false]
  rcases (childPhase_mono h).eq_or_lt with he | he
  · by_cases ho : childPhase d' = 1
    · simp [he, ho]
    · simp only [he, ho, ite_false]
      exact Nat.add_le_add_left (childRank_mono h) _
  · have hb : (if childPhase d = 1 then 0 else childRank d) < m * k + 1 := by
      split
      · exact Nat.succ_pos _
      · exact childRank_lt d
    have hmul := Nat.mul_le_mul_left (m * k + 1) he
    rw [Nat.mul_succ] at hmul
    omega

theorem childCode_eq_iff (bad : Prop) {d d' : DigitCell m k} (h : d ≤ d') :
    childCode bad d = childCode bad d' ↔ childLabel bad d = childLabel bad d' := by
  by_cases hd : bad
  · simp only [childCode, childLabel, hd, true_or, ite_true, Option.some.injEq]
    exact ⟨childRank_eq h, congrArg childRank⟩
  have hp (b : DigitCell m k) :
      childLabel bad b = if childPhase b = 1 then none else some b := by
    by_cases hb : expandedBoundary b
    · have he : childPhase b ≠ 1 := fun he => (childPhase_eq_one b).mp he hb
      simp [childLabel, hd, hb, he]
    · simp [childLabel, hd, hb, (childPhase_eq_one b).mpr hb]
  rw [hp, hp]
  constructor
  · intro he
    have he' := congrArg (fun q : ℕ => q / (m * k + 1)) he
    rw [divided_childCode bad hd d, divided_childCode bad hd d'] at he'
    by_cases ho : childPhase d' = 1
    · simp [he', ho]
    · simp only [he', ho, ite_false, Option.some.injEq]
      apply childRank_eq h
      simp only [childCode, hd, ite_false, he', ho, Nat.add_right_inj] at he
      exact he
  · intro he
    by_cases ho : childPhase d = 1 <;> by_cases ho' : childPhase d' = 1
    · simp [childCode, hd, ho, ho']
    · simp [ho, ho'] at he
    · simp [ho, ho'] at he
    · simp only [ho, ho', ite_false, Option.some.injEq] at he
      rw [he]

@[simp] theorem childLabel_none {bad : Prop} (d : DigitCell m k) :
    childLabel bad d = none ↔ ¬ bad ∧ ¬ expandedBoundary d := by
  by_cases h : bad <;> by_cases hd : expandedBoundary d <;> simp [childLabel, h, hd]

@[simp] theorem childLabel_some {bad : Prop} (d b : DigitCell m k) :
    childLabel bad d = some b ↔ (bad ∨ expandedBoundary b) ∧ d = b := by
  by_cases hb : bad ∨ expandedBoundary d
  · simp only [childLabel, hb, ite_true, Option.some.injEq]
    exact ⟨fun he => ⟨he ▸ hb, he⟩, And.right⟩
  · simp only [childLabel, hb, ite_false, reduceCtorEq, false_iff, not_and]
    exact fun hr he => hb (he.symm ▸ hr)

end Label

variable {U : Type} [Fintype U] [DecidableEq U] {m e n : ℕ}
  {s : Finset (Idx U e n)} {u : U ≃ Fin (m + 1)} {k j w : ℕ}

/-- The translated central box is horizontal. Its terms come from one
position and may lie at any height. -/
structure CentralLayout (u : U ≃ Fin (m + 1)) (s : Finset (Idx U e n)) (k j w : ℕ) where
  root : Point (Fin m)
  position : Fin e
  samePosition : ∀ x : s, x.val.1 = position
  posWidth : 0 < w
  posChildren : 0 < k
  bounds : ∀ x : s, ∀ i, root i ≤ base u x.val i ∧
    base u x.val i < root i + (k ^ j * k) * w

namespace CentralLayout
variable (T : CentralLayout u s k j w)

def address (x : s) : Digit (Fin m) (k ^ j * k) :=
  fun i => ⟨(base u x.val i - T.root i) / w, by
    apply (Nat.div_lt_iff_lt_mul T.posWidth).2
    have := T.bounds x i
    omega⟩

def parentDigit (x : s) : Digit (Fin m) (k ^ j) := fun i => (T.address x i).divNat
def localDigit (x : s) : DigitCell m k := fun i => (T.address x i).modNat
def parent (x : s) : Parent m k j := (pathEquiv k j).symm (T.parentDigit x)

omit [Fintype U] [DecidableEq U] in
@[simp] theorem parent_apply (x : s) : pathEquiv k j (T.parent x) = T.parentDigit x :=
  (pathEquiv k j).apply_symm_apply _

omit [Fintype U] [DecidableEq U] in
theorem address_mono {x y : s} (h : Below x.val y.val) : T.address x ≤ T.address y :=
  fun i => Nat.div_le_div_right (Nat.sub_le_sub_right (h.2 (u.symm i.castSucc)) _)

omit [Fintype U] [DecidableEq U] in
theorem parentDigit_mono {x y : s} (h : Below x.val y.val) : T.parentDigit x ≤ T.parentDigit y :=
  fun i => Nat.div_le_div_right (T.address_mono h i)

omit [Fintype U] [DecidableEq U] in
theorem localDigit_mono {x y : s} (h : Below x.val y.val) (hp : T.parent x = T.parent y) :
    T.localDigit x ≤ T.localDigit y := by
  intro i
  have hd := congrFun (congrArg (pathEquiv k j) hp) i
  simp only [parent_apply] at hd
  have hx := Nat.mod_add_div (T.address x i : ℕ) k
  have hy := Nat.mod_add_div (T.address y i : ℕ) k
  have ha : (T.address x i : ℕ) ≤ (T.address y i : ℕ) := T.address_mono h i
  have hq : (T.address x i : ℕ) / k = (T.address y i : ℕ) / k := congrArg Fin.val hd
  rw [hq] at hx
  change (T.address x i : ℕ) % k ≤ (T.address y i : ℕ) % k
  omega

def coarse : Cells (Parent m k j) s where
  owner := T.parent
  potential x := ∑ i, (T.parentDigit x i : ℕ)
  pos := fun {_ _} _ => (T.samePosition _).trans (T.samePosition _).symm
  mono h := Finset.sum_le_sum fun i _ => T.parentDigit_mono h i
  same {x y} h := by
    constructor
    · intro he
      apply (pathEquiv k j).injective
      rw [parent_apply, parent_apply]
      funext i
      apply Fin.ext
      exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun l => (T.parentDigit x l : ℕ)) (g := fun l => (T.parentDigit y l : ℕ))
        (fun l _ => T.parentDigit_mono h l)).mp
        he i (Finset.mem_univ i)
    · intro he
      have h' := congrArg (pathEquiv k j) he
      simpa only [parent_apply] using congrArg (fun d => ∑ i, (d i : ℕ)) h'

def cells (badParent : Parent m k j → Prop) : Cells (CentralLabel m k j) s :=
  T.coarse.refineBy
    (fun x => childLabel (badParent (T.parent x)) (T.localDigit x))
    (fun x => childCode (badParent (T.parent x)) (T.localDigit x))
    (fun {_ _} h hu => by
      change T.parent _ = T.parent _ at hu
      rw [← hu]
      exact childCode_mono _ (T.localDigit_mono h hu))
    (fun {_ _} h hu => by
      change T.parent _ = T.parent _ at hu
      rw [← hu]
      exact childCode_eq_iff _ (T.localDigit_mono h hu))

omit [Fintype U] [DecidableEq U] in
theorem address_box (x : s) (i : Fin m) :
    T.root i + (T.address x i : ℕ) * w ≤ base u x.val i ∧
      base u x.val i < T.root i + (T.address x i : ℕ) * w + w := by
  have h₀ := (T.bounds x i).1
  have h₁ := Nat.div_mul_le_self (base u x.val i - T.root i) w
  have h₂ := Nat.lt_div_mul_add (a := base u x.val i - T.root i) T.posWidth
  change T.root i + (base u x.val i - T.root i) / w * w ≤ base u x.val i ∧
    base u x.val i < T.root i + (base u x.val i - T.root i) / w * w + w
  omega

def parentOrigin (p : Parent m k j) : Point (Fin m) :=
  child (k * w) T.root (pathEquiv k j p)

def coreOrigin (p : Parent m k j) : Point (Fin m) := fun i => T.parentOrigin p i + 2 * w
abbrev coreWidth (k w : ℕ) : ℕ := (k - 4) * w

omit [Fintype U] [DecidableEq U] in
theorem local_box (x : s) (i : Fin m) :
    child w (T.parentOrigin (T.parent x)) (T.localDigit x) i ≤ base u x.val i ∧
      base u x.val i < child w (T.parentOrigin (T.parent x)) (T.localDigit x) i + w := by
  have he : child w (T.parentOrigin (T.parent x)) (T.localDigit x) i =
      T.root i + (T.address x i : ℕ) * w := by
    simp only [child, parentOrigin, parent_apply, parentDigit, localDigit]
    let d : ℕ := T.address x i
    change T.root i + d / k * (k * w) + d % k * w = T.root i + d * w
    rw [show T.root i + d / k * (k * w) + d % k * w =
      T.root i + (d % k + k * (d / k)) * w by ring, Nat.mod_add_div]
  rw [he]
  exact T.address_box x i

omit [Fintype U] [DecidableEq U] in
theorem core_box (hk : 4 ≤ k) (x : s) (hb : ¬ expandedBoundary (T.localDigit x)) (i : Fin m) :
    T.coreOrigin (T.parent x) i ≤ base u x.val i ∧
      base u x.val i < T.coreOrigin (T.parent x) i + coreWidth k w := by
  have hlo : 2 ≤ (T.localDigit x i : ℕ) := le_of_not_gt fun h => hb ⟨i, Or.inl h⟩
  have hhi : (T.localDigit x i : ℕ) + 1 ≤ k - 2 := by
    have h : (T.localDigit x i : ℕ) + 2 < k := lt_of_not_ge fun h => hb ⟨i, Or.inr h⟩
    omega
  have hl := Nat.mul_le_mul_right w hlo
  have hh := Nat.mul_le_mul_right w hhi
  rw [Nat.add_mul, Nat.one_mul] at hh
  have he : 2 * w + (k - 4) * w = (k - 2) * w := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hb' := T.local_box x i
  simp only [coreOrigin, coreWidth]
  simp only [child] at hb'
  omega

end CentralLayout
end HilbertQuarter.Mesh
