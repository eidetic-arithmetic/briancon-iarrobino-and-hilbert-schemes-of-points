import SchemeBand
import Pieces

/-!
# A finite combinatorial certificate for the two scheme dimensions

The input uses only integers, labelled terms and incidences. In
particular there is no dimension bound on invariant spaces in the input.
-/
noncomputable section
namespace HilbertQuarter
open Branch Sample Invariant Box
open scoped Classical

structure Subdivision {U : Type} [Fintype U] [DecidableEq U] {e n : ℕ}
    (s : Finset (Idx U e n)) where
  labels : ℕ
  terms : s → Term (Fin labels) U
  potential : s → ℕ
  weights : Fin labels → U → ℕ
  height : Fin labels → ℕ
  copies : Fin labels → ℕ
  slopes : Keys copies → Slope
  side : Keys copies → Bool
  inj : Function.Injective terms
  convex : Sample.Convex terms
  pos : ∀ j i, 0 < weights j i
  fits : Fits terms weights height
  enough : Capacity terms weights height copies
  allowed : ∀ i, Allowed (weights i.1) (slopes i) (side i)
  increasing : ∀ (u : U) (x y : s) (h : (y.val.2 u).val + 1 < n),
    x.val = up y.val u h → potential y ≤ potential x
  incidence : ∀ (u : U) (x y : s), terms x = Sample.next (terms y) u ↔
    potential x = potential y ∧ ∃ h, x.val = up y.val u h

namespace Subdivision
variable {U : Type} [Fintype U] [DecidableEq U] {e n : ℕ}
  {s : Finset (Idx U e n)} (P : Subdivision s)

def budget := total P.slopes P.side / 2

theorem bound (K : Type) [Field K] [Infinite K] :
    Bound (Band.cut s (nil K U e n)) ↑P.budget := by
  have h : Filtered (Band.cut s (nil K U e n)) P.potential (fun _ => 0) (fun _ => 0) := by
    intro u x y hx
    by_cases h : (y.val.2 u).val + 1 < n
    · apply P.increasing u x y h
      by_contra hn
      unfold up at hn
      simp [Band.cut,Box.nil,Box.shift,Box.column,h,hn] at hx
    simp [Band.cut,Box.nil,Box.shift,Box.column,h] at hx
  apply filtered_bound h
  have he : initial (Band.cut s (nil K U e n)) P.potential (fun _ => 0) (fun _ => 0) =
      edges K P.terms := by
    funext u
    ext x y
    simp only [initial,Matrix.of_apply,Nat.add_zero,edges,P.incidence]
    by_cases ht : (y.val.2 u).val + 1 < n
    · simp [Band.cut,Box.nil,Box.shift,Box.column,ht,Pi.single_apply,up,ite_and]
    simp [Band.cut,Box.nil,Box.shift,Box.column,ht]
  rw [he]
  exact pieces K P.inj P.convex P.pos P.fits P.enough P.allowed

end Subdivision

namespace QuotScheme
open Monomial ChartRing
attribute [local instance] varType
variable (K : Type) [Field K] (m e n : ℕ) [NeZero n]

theorem via_pieces (he : 0 < e) {D b : ℕ} [NeZero D]
    (h : ∀ (E : Type) [Field E] [Infinite E] [Algebra K E] (O : Finset (Idx (Var m) e n)),
      Down O → Borel E (Box.order m) O → O.card = n →
      ∃ P : Subdivision (band O (grid D O)), bill D O + P.budget ≤ b) :
    topologicalKrullDim (scheme K true m e n) ≤ ↑b ∧
      topologicalKrullDim (scheme K false m e n) ≤ ↑((m+1)*n + b) := by
  apply via_band K m e n he (D := D)
  intro E _ _ _ O ho hb hn
  obtain ⟨P,hP⟩ := h E O ho hb hn
  exact ⟨_,hP,P.bound E⟩

end QuotScheme
end HilbertQuarter
