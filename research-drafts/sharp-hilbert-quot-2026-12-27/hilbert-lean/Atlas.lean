import ChartRing

/-!
# Krull dimensions on the normalized matrix charts

Take the supremum over all choices of an ordered monomial basis. The cutoff
in the lower estimate is outside *both* the field and rank quantifiers.
-/
noncomputable section
namespace HilbertQuarter.Atlas
open Monomial MatrixChart ChartRing Lower Transfer

def dimension (K : Type) [Field K] (m e n : ℕ) (p : Bool) : WithBot ℕ∞ :=
  ⨆ (L : Frame m e) (_ : Valid L n), ringKrullDim (ChartRing.Ring K L n p)

variable {m e n d : ℕ} {p : Bool} {K : Type} [Field K]

theorem bound : dimension K m e n p ≤ ↑((e+(m+1)*n)*n) :=
  iSup_le fun L => iSup_le fun h => ambient L h p

theorem chain_le (hc : hasChain K m e n d p) : ↑d ≤ dimension K m e n p := by
  obtain ⟨L,ord,sz,nd,all,h⟩ := hc
  have hv : Valid L n := ⟨ord,sz,nd,all⟩
  have hi : (d : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n p) :=
    KrullChart.lower (fun x => (zero_iff L hv p x).mp) h
  exact hi.trans (le_iSup₂_of_le L hv le_rfl)

theorem le_of_chains [IsAlgClosed K] {c : WithBot ℕ∞}
    (h : ∀ i, hasChain K m e n i p → (i : WithBot ℕ∞) ≤ c) :
    dimension K m e n p ≤ c := by
  refine iSup_le fun L => iSup_le fun hv => ?_
  rw [ringKrullDim,Order.krullDim]
  refine iSup_le fun q => ?_
  exact h _ ⟨L,hv.ordinary,hv.size,hv.unique,hv.all,
    (geometric_iff L hv p _).mpr (Order.LTSeries.length_le_krullDim q)⟩

theorem iff_chains [IsAlgClosed K] : ↑d ≤ dimension K m e n p ↔ hasChain K m e n d p := by
  refine ⟨fun hd => ?_,chain_le⟩
  by_contra nh
  have small (i) (h : hasChain K m e n i p) : i < d := by
    by_contra! hi
    obtain ⟨L,o,l,u,a,S,hS,st⟩ := h
    exact nh ⟨L,o,l,u,a,S,fun j hj => hS j (hj.trans hi),fun j hj => st j (hj.trans_le hi)⟩
  cases d with
  | zero =>
    have h : dimension K m e n p ≤ ⊥ :=
      le_of_chains fun i hi => False.elim (Nat.not_lt_zero i (small i hi))
    exact (WithBot.coe_ne_bot (a := (0 : ℕ∞))) (by simpa using le_bot_iff.mp (hd.trans h))
  | succ d =>
    have h : dimension K m e n p ≤ ↑d :=
      le_of_chains fun i hi => Nat.cast_le.mpr (Nat.le_of_lt_succ (small i hi))
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp (hd.trans h))

theorem inclusion [IsAlgClosed K] :
    dimension K m e n true ≤ dimension K m e n false :=
  le_of_chains fun _ h => chain_le (ChartDimension.inclusion h)

theorem attained [IsAlgClosed K] (h : hasChain K m e n d p) :
    ∃ i L, Valid (m := m) (e := e) L n ∧
      dimension K m e n p = (i : ℕ) ∧
      ringKrullDim (ChartRing.Ring K L n p) = ↑i := by
  have ub (j) (hj : hasChain K m e n j p) : j ≤ (e+(m+1)*n)*n :=
    Nat.cast_le.mp ((chain_le hj).trans bound)
  obtain ⟨i,hi,hm⟩ := ChartDimension.max_exists _ _ d h ub
  have eq : dimension K m e n p = ↑i :=
    le_antisymm (le_of_chains fun j hj => Nat.cast_le.mpr (hm j hj)) (chain_le hi)
  obtain ⟨L,o,l,u,a,hc⟩ := hi
  have v : Valid L n := ⟨o,l,u,a⟩
  refine ⟨i,L,v,eq,le_antisymm ?_ ((geometric_iff L v p i).mp hc)⟩
  rw [← eq]
  exact le_iSup₂_of_le L v le_rfl

theorem layer_lower [Infinite K] (he : 0 < e) {j : ℕ} (hj : 1 ≤ j)
    (hn : midpoint m e j ≤ n) (p : Bool) :
    ↑(grass (e*layer m (j-1))) ≤ dimension K m e n p := by
  let u := Infinite.natEmbedding K
  obtain ⟨L,kill,cap,hs,hl,un,full,cut,_,hc⟩ :=
    GeometricLower.construct _ (complete m e he) u u.injective he n j hj hn
  apply chain_le
  apply MatrixChart.move
  refine ⟨L,hs,hl,un,full,enlarge ?_ hc⟩
  intro f hf
  exact ⟨hf.1,fun _ => ⟨cap,fun x hx => hf.2 x (cut x hx)⟩⟩

/-- The same lower dimension and threshold work over all infinite fields,
including all algebraically closed fields of arbitrary characteristic. -/
theorem uniform_lower (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ∃ C, ∀ e n : ℕ, 0 < e → C * e ≤ n → ∃ d : ℕ,
      e^2 * (fac (m+1)*n)^(2*m) * k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1) * (k+1)^(2*m*(m+1)) ∧
      ∀ (K : Type) [Field K] [Infinite K] (p : Bool),
        ↑d ≤ dimension K m e n p := by
  let j := 2*fac m+k*(m+3)+1
  refine ⟨layer (m+1) (j-1),?_⟩
  intro e n he hn
  rw [Nat.mul_comm] at hn
  have hs : midpoint m e j ≤ n := Nat.le_trans (Nat.sub_le _ _) hn
  obtain ⟨i,hi,h0,h1⟩ := Lower.last m e n j he (by unfold j; omega) hs
  unfold midpoint at h1
  rw [Nat.add_sub_cancel] at h1
  unfold j at hi
  refine ⟨grass (e*layer m (i-1)),?_,fun K _ _ p => layer_lower he (by omega) h0 p⟩
  exact half_layer m i e n k _ hm he (by omega) (by omega) (by omega) (Nat.le_refl _)

end HilbertQuarter.Atlas
