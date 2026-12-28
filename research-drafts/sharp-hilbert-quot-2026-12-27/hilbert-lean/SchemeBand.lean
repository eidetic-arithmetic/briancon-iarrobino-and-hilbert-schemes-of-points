import MovingSupport
import InfiniteBox
import PunctualRead

/-!
# Finite reduction of the scheme upper bound to monomial bands

Both statements are over every field. The first one is an equivalence.
The second one retains all mixtures of the generator positions.
-/
noncomputable section
namespace HilbertQuarter.QuotScheme
open Box Plucker ChartRing Monomial Module
open scoped Classical
attribute [local instance] varType
variable (K : Type) [Field K] (m e n : ℕ) [NeZero n]

theorem box_iff (b : ℕ) :
    topologicalKrullDim (scheme K true m e n) ≤ ↑b ↔
      ∀ (L : Type) [Field L] [Algebra K L] (W : Submodule L (Idx (Var m) e n → L)),
        Kept (nil L (Var m) e n) W →
        n + finrank L W = Fintype.card (Idx (Var m) e n) → cost K W ≤ ↑b := by
  rw [upper_iff]
  constructor
  · intro h L _ _ W hw hd
    obtain ⟨P,hP,x,hx,hc⟩ := punctual W hw K hd
    let _ := colType P hP
    exact hc.trans (h P hP L x hx)
  · intro h P _ hP L _ _ x hx
    obtain ⟨hw,hd,hc⟩ := punctual_record P hP hx K
    exact hc.trans (h L _ hw hd)

def BandEstimate (D b : ℕ) [NeZero D] :=
  ∀ (E : Type) [Field E] [Infinite E] [Algebra K E] (O : Finset (Idx (Var m) e n)),
    Down O → Borel E (Box.order m) O → O.card = n →
      ∃ d : ℕ, bill D O + d ≤ b ∧
        Invariant.Bound (Band.cut (band O (grid D O)) (nil E (Var m) e n)) ↑d

theorem via_band (he : 0 < e) {D b : ℕ} [NeZero D] (h : BandEstimate K m e n D b) :
    topologicalKrullDim (scheme K true m e n) ≤ ↑b ∧
      topologicalKrullDim (scheme K false m e n) ≤ ↑((m+1)*n + b) := by
  have hp : topologicalKrullDim (scheme K true m e n) ≤ ↑b := by
    apply (box_iff K m e n b).mpr
    intro L _ _ W hw hd
    obtain ⟨E,_,_,_,O,hO,hb,ho,_,hc⟩ := any_field K he W hw hd
    obtain ⟨d,hle,hB⟩ := h E O hO hb ho
    exact (hc D d hB).trans (by rw [← Nat.cast_add]; exact Nat.cast_le.mpr hle)
  exact ⟨hp,(moving K m e n (NeZero.pos n)).trans (by
    rw [Nat.cast_add]
    exact add_le_add le_rfl hp)⟩

end HilbertQuarter.QuotScheme
