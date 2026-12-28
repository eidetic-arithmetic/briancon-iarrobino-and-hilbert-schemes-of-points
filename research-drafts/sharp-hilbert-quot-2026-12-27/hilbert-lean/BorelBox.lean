import ShearAction
import PivotJets
import GridCost

/-!
# Simultaneous Borel selection, jet recovery and sparse reduction
-/
noncomputable section
namespace HilbertQuarter.Box
open Plucker Echelon Module
variable {U K F J : Type} [Fintype U] [DecidableEq U] [Field K] [Field F] [Algebra K F]
  [Fintype J] [DecidableEq J] {n e r : ℕ} [NeZero n]

/-- A power of variable j can move to an earlier variable i whenever the
actual binomial coefficient is nonzero in the ground field. -/
def Borel (K : Type) [Field K] (u : U ≃ Fin r) (O : Finset (Idx U e n)) : Prop :=
  ∀ b ∉ O, ∀ i j, u i < u j → ∀ (k : ℕ) (hj : k ≤ (b.2 j).val) (hi : (b.2 i).val + k < n),
    ((b.2 j).val.choose k : K) ≠ 0 → trade b i j k hj hi ∉ O

structure Matches (K : Type) [Field K] [Algebra K F]
    (W Y : Submodule F (Idx U e n → F)) : Prop where
  kept : Kept (nil F U e n) Y
  deep : tailSpace F U e n n ≤ Y
  rank : finrank F Y = finrank F W
  jets : ∀ d, jetRank Y d = jetRank W d
  count : cost K Y = cost K W

variable {W : Submodule F (Idx U e n → F)} {w : U → ℕ} {c : Fin e → ℕ}
  {p : J → Idx U e n} {X : Matrix (Idx U e n) J F} {u : U ≃ Fin r}

omit [DecidableEq J] in
theorem Matches.change (h : Matches K W (space X))
    (ha : Function.Injective (weight (n := n) w c)) {i j : U} (hij : w i < w j) (t : K) :
    Matches K W (space (shear e n i j (algebraMap K F t) * X)) := by
  rw [space,Matrix.mulVecLin_mul,LinearMap.range_comp]
  have hinj := shear_injective ha hij (algebraMap K F t)
  have ne : i ≠ j := fun he => hij.ne (congrArg w he)
  refine ⟨shear_kept ha hij _ h.kept h.deep,?_,?_,?_,?_⟩
  · rw [← shear_tail ha hij (algebraMap K F t) n]
    exact Submodule.map_mono h.deep
  · exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm.trans h.rank
  · exact fun d => (shear_jet ha hij _ _ d).trans (h.jets d)
  · exact (Invariant.cost_map _ (shear_rat ne t) hinj _).trans h.count

variable [Infinite K]

theorem chosen_borel (he : 0 < e) (h : Best (Matches K W) (weight (priority e n u) Fin.val) p X) :
    Borel K u (standard p) := by
  intro b hb i j hu k hj hi hn
  rw [mem_standard,not_not] at hb ⊢
  obtain ⟨x,rfl⟩ := hb
  have hw := priority_lt e n u he hu
  have ne : i ≠ j := fun h => hu.ne (congrArg u h)
  apply h.borel (priority_inj u) (shear_contracts K F hw)
    (fun t => ?_) (fun a => ?_) (fun a b => shear_prior hw) (k := x)
  · simp only [map_one,one_pow]
    rw [shear_at ne,one_pow,mul_one,← map_natCast (algebraMap K F)]
    simpa only [map_zero] using (algebraMap K F).injective.ne hn
  · have hx := h.chosen.change (priority_inj u) hw (t ^ (priority e n u j - priority e n u i))
    rw [map_pow] at hx
    exact hx
  · rw [shear_diag ne]
    exact one_ne_zero

/-- All positions are kept in one invariant-subspace problem. This
selection over an infinite field needs no parameter allowance for GL. -/
theorem reduce (K : Type) [Field K] [Algebra K F] [Infinite K]
    (u : U ≃ Fin r) (he : 0 < e) (W : Submodule F (Idx U e n → F))
    (hw : Kept (nil F U e n) W) (ht : tailSpace F U e n n ≤ W)
    (hd : n + finrank F W = Fintype.card (Idx U e n)) :
    ∃ O : Finset (Idx U e n), Down O ∧ Borel K u O ∧ O.card = n ∧
      (∀ d, jetRank W d = (early O d).card) ∧
      ∀ (D : ℕ) [NeZero D] (b : Cardinal),
        Invariant.Bound (Band.cut (band O (grid D O)) (nil K U e n)) b →
        cost K W ≤ ↑(bill D O) + b := by
  have h0 : Matches K W W := ⟨hw,ht,rfl,fun _ => rfl,rfl⟩
  obtain ⟨s,p,X,h⟩ := Echelon.choose (weight (priority e n u) Fin.val) ⟨W,h0⟩
  have hc := h.chosen
  have ha := priority_inj (n := n) (e := e) u
  refine ⟨standard p,down ha h.ordered hc.kept,chosen_borel he h,?_,?_,?_⟩
  · have hh := h.ordered.card_standard
    rw [hc.rank] at hh
    omega
  · exact fun d => (hc.jets d).symm.trans
      (jet_eq h.ordered (fun _ _ hlt => degree_lt_weight u hlt) d)
  · intro D _ b hB
    rw [← hc.count]
    exact tested D K ha h.ordered hc.kept hB

end HilbertQuarter.Box
