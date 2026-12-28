import AllFields
import BoxPunctual

/-!
# The cost of moving support

Over any base field the unrestricted dimension on affine r-space is at
most the punctual dimension plus r n. This comparison uses neither a
decomposition into geometric supports nor a separability hypothesis.
-/
noncomputable section
namespace HilbertQuarter
open Parameters Plucker ChartRing ChartPoints MatrixChart Monomial Jets Module
open scoped Classical
attribute [local instance] varType
variable {K L U : Type} [Field K] [Field L] [Algebra K L]
    [Fintype U] [DecidableEq U] {m e n : ℕ}

namespace Box

theorem zero_fiber (K : Type) [Field K] [Algebra K L]
    (c : U × Fin n → L) (W : Submodule L (Idx U e n → L)) (hw : Kept (shift e c) W) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (generated K c) F)
      (Z : Submodule F (Idx U e n → F)),
      Kept (nil F U e n) Z ∧ finrank L W = finrank F Z ∧
      cost (generated K c) W ≤ cost (generated K c) Z := by
  let E := generated K c
  let c' : U × Fin n → E := fun i => ⟨c i,Parameters.mem K c i⟩
  have h : Kept (Invariant.extend (shift e c') L) W := by
    have eq : Invariant.extend (shift e c') L = shift e c := by
      funext u
      exact shift_map (algebraMap E L) c' u
    rwa [eq]
  obtain ⟨F,_,_,Z,hZ,he,hc⟩ := Invariant.filtered_point (filtered e c') W h
  rw [limit,nil_extend] at hZ
  exact ⟨F,inferInstance,inferInstance,Z,hZ,he,hc⟩

variable [NeZero n]

theorem localize (K : Type) [Field K] [Algebra K L]
    (P : Frame m e) [Finite (Col P)] (hP : ChartRing.Valid P n)
    (x : Cell P → L) {p : Bool} (hx : Normal P n p (ops P x) (generators P x)) :
    ∃ d : ℕ, count K x ≤ ↑((m+1)*n+d) ∧ (d : WithBot ℕ∞) ≤ Atlas.dimension K m e n true := by
  obtain ⟨c,W,hw,hd,hc⟩ := record P hP K hx
  let E := generated K c
  obtain ⟨F,_,_,Z,hZ,he,hZc⟩ := zero_fiber K c W hw
  rw [he] at hd
  obtain ⟨P',hP',y,hy,hcost⟩ := punctual Z hZ E hd
  let _ := colType P' hP'
  let d := (count E y).toNat
  have heq : (d : Cardinal) = count E y :=
    Cardinal.cast_toNat_of_lt_aleph0 (Parameters.finite E y)
  refine ⟨d,?_,?_⟩
  · rw [Nat.cast_add,heq]
    apply hc.trans
    apply add_le_add _ (hZc.trans hcost)
    simpa [Cardinal.mk_fintype,var_card] using Parameters.bound K c
  · have H : (d : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring E P' n true) :=
      (ChartRank.detect E P' hP' true).mpr ⟨F,inferInstance,inferInstance,y,hy,heq.le⟩
    exact H.trans ((le_iSup₂_of_le P' hP' le_rfl).trans (Atlas.restriction K E m e n true))

end Box

theorem QuotScheme.moving (K : Type) [Field K] (m e n : ℕ) (hn : 0 < n) :
    topologicalKrullDim (QuotScheme.scheme K false m e n) ≤
      ↑((m+1)*n) + topologicalKrullDim (QuotScheme.scheme K true m e n) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [QuotScheme.dim_eq,QuotScheme.dim_eq]
  refine iSup_le fun P => iSup_le fun hv => ?_
  let _ := colType P hv
  rw [ringKrullDim,Order.krullDim]
  refine iSup_le fun s => ?_
  obtain ⟨F,_,_,x,hx,hr⟩ := (ChartRank.detect K P hv false).mp
    (Order.LTSeries.length_le_krullDim s)
  obtain ⟨d,hc,hd⟩ := Box.localize K P hv x hx
  have le : s.length ≤ (m+1)*n+d := Nat.cast_le.mp (hr.trans hc)
  exact (Nat.cast_le (α := WithBot ℕ∞) |>.mpr le).trans (by
    rw [Nat.cast_add]
    exact add_le_add le_rfl hd)

theorem HilbertScheme.moving (K : Type) [Field K] (m n : ℕ) (hn : 0 < n) :
    topologicalKrullDim (HilbertScheme.scheme K false m n) ≤
      ↑((m+1)*n) + topologicalKrullDim (HilbertScheme.scheme K true m n) :=
  QuotScheme.moving K m 1 n hn

end HilbertQuarter
