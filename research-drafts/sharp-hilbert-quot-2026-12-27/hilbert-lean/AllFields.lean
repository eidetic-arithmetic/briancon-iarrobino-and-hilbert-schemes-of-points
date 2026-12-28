import ChartRank
import HilbertScheme

/-!
# The upper-bound test and the sharp lower bound over every field

No cardinality hypothesis on the base field occurs in any statement here.
-/
noncomputable section
namespace HilbertQuarter
open ChartRing ChartPoints MatrixChart Jets Parameters Lower

namespace QuotScheme
variable (K : Type) [Field K] (p : Bool) (m e n : ℕ)

theorem upper_iff (b : ℕ) :
    topologicalKrullDim (scheme K p m e n) ≤ ↑b ↔
      ∀ (L : Frame m e) [Finite (Col L)], Valid L n →
        ∀ (F : Type) [Field F] [Algebra K F] (x : Cell L → F),
          Normal L n p (ops L x) (generators L x) → count K x ≤ ↑b := by
  rw [dim_eq]
  constructor
  · intro h L _ hv F _ _ x hx
    let d := (count K x).toNat
    have ht : count K x < Cardinal.aleph0 := by
      let _ := varType m
      exact (Parameters.bound K x).trans_lt (Cardinal.lt_aleph0_of_finite _)
    have he : (d : Cardinal) = count K x := Cardinal.cast_toNat_of_lt_aleph0 ht
    have hd : (d : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n p) :=
      (ChartRank.detect K L hv p).mpr ⟨F,inferInstance,inferInstance,x,hx,he.le⟩
    rw [← he,Nat.cast_le]
    exact Nat.cast_le.mp (hd.trans ((le_iSup₂_of_le L hv le_rfl).trans h))
  · intro h
    refine iSup_le fun L => iSup_le fun hv => ?_
    let _ := colType L hv
    rw [ringKrullDim,Order.krullDim]
    refine iSup_le fun s => ?_
    obtain ⟨F,_,_,x,hx,he⟩ := (ChartRank.detect K L hv p).mp
      (Order.LTSeries.length_le_krullDim s)
    exact Nat.cast_le.mpr (Nat.cast_le.mp (he.trans (h L hv F x hx)))

theorem punctual_le :
    topologicalKrullDim (scheme K true m e n) ≤ topologicalKrullDim (scheme K false m e n) := by
  rw [dim_eq,dim_eq]
  refine iSup_le fun L => iSup_le fun hv => le_iSup₂_of_le L hv ?_
  let _ := colType L hv
  rw [ringKrullDim,Order.krullDim]
  refine iSup_le fun s => ?_
  obtain ⟨F,_,_,x,hx,he⟩ := (ChartRank.detect K L hv true).mp
    (Order.LTSeries.length_le_krullDim s)
  exact (ChartRank.detect K L hv false).mpr
    ⟨F,inferInstance,inferInstance,x,⟨hx.1,hx.2.1,by simp⟩,he⟩

theorem all_fields_lower (hm : 2 ≤ m) (k : ℕ) :
    ∃ C, ∀ e n : ℕ, 0 < e → C * e ≤ n → ∃ d : ℕ,
      e^2 * (fac (m+1)*n)^(2*m) * k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1) * (k+1)^(2*m*(m+1)) ∧
      ∀ (K : Type) [Field K] (p : Bool),
        ↑d ≤ topologicalKrullDim (scheme K p m e n) := by
  simp_rw [dim_eq]
  exact Atlas.all_fields_lower m hm k

end QuotScheme

theorem HilbertScheme.all_fields_lower (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ∃ C, ∀ n : ℕ, C ≤ n → ∃ d : ℕ,
      (fac (m+1)*n)^(2*m) * k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1) * (k+1)^(2*m*(m+1)) ∧
      ∀ (K : Type) [Field K] (p : Bool),
        ↑d ≤ topologicalKrullDim (HilbertScheme.scheme K p m n) := by
  obtain ⟨C,hC⟩ := QuotScheme.all_fields_lower m hm k
  refine ⟨C,fun n hn => ?_⟩
  simpa [HilbertScheme.scheme] using hC 1 n (by decide) (by simpa)

end HilbertQuarter
