import PlaneFlag

/-!
# Nilpotent profiles using ranks of powers on subquotients

For B inside W the j-th number of the profile is the drop in the ranks
of the j-th and (j+1)-st powers acting on W/B. No Jordan form is needed.
-/
noncomputable section
namespace HilbertQuarter.PowerProfile
open Module Join
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
  {W B C : Submodule F V} {U : End F V}

def level (U : End F V) (W B : Submodule F V) (j : ℕ) := W.map (U^j) ⊔ B
def drop (U : End F V) (W B : Submodule F V) (j : ℕ) :=
  finrank F (level U W B j) - finrank F (level U W B (j+1))
def room (U : End F V) (W B : Submodule F V) := W ⊓ B.comap U

structure Stable (U : End F V) (W B : Submodule F V) : Prop where
  le : B ≤ W
  big : Fixed U W
  small : Fixed U B

theorem level_zero (h : B ≤ W) : level U W B 0 = W := by
  rw [level,pow_zero,show (1 : End F V) = LinearMap.id from rfl,
    Submodule.map_id,sup_eq_left.mpr h]

theorem next (h : Fixed U B) (W : Submodule F V) (j : ℕ) :
    level U W B (j+1) = (level U W B j).map U ⊔ B := by
  have hl : B.map U ≤ B := by rintro _ ⟨x,hx,rfl⟩; exact h x hx
  rw [level,level,pow_succ',show U * U^j = U.comp (U^j) from rfl,
    Submodule.map_comp,Submodule.map_sup,sup_assoc,sup_eq_right.mpr hl]

theorem decreases (h : Fixed U W) (B : Submodule F V) (j : ℕ) :
    level U W B (j+1) ≤ level U W B j :=
  sup_le_sup (h.deeper (show j ≤ j+1 by omega)) le_rfl

theorem last {m : ℕ} (hm : U ^ m = 0) (W B : Submodule F V) : level U W B m = B := by
  rw [level,hm,Submodule.map_zero,bot_sup_eq]

theorem Stable.nested (h : Stable U W B) (j : ℕ) : Stable U (level U W B j) B := by
  refine ⟨le_sup_right,fun a ha => ?_,h.small⟩
  apply decreases h.big B j
  rw [next h.small]
  exact (show (level U W B j).map U ≤ (level U W B j).map U ⊔ B from le_sup_left) ⟨a,ha,rfl⟩

theorem Stable.inside (h : Stable U W B) : B ≤ room U W B :=
  fun x hx => ⟨h.le hx,h.small x hx⟩

variable [FiniteDimensional F V]

theorem quotient_rank {A D : Submodule F V} (h : D ≤ A) :
    finrank F (A.map D.mkQ) = finrank F A - finrank F D := by
  have he := LinearIndex.rank_null A D.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr h] at he
  omega

theorem room_rank (U : End F V) (W B : Submodule F V) :
    finrank F (room U W B) + (finrank F ↥(W.map U ⊔ B) - finrank F B) =
      finrank F W := by
  have he := LinearIndex.rank_null W (B.mkQ.comp U)
  have hk : W.map (B.mkQ.comp U) = (W.map U ⊔ B).map B.mkQ := by
    rw [Submodule.map_comp,Submodule.map_sup,eq_comm,sup_eq_left]
    rintro _ ⟨x,hx,rfl⟩
    rw [show B.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hx]
    exact Submodule.zero_mem _
  rw [hk,quotient_rank le_sup_right,LinearMap.ker_comp,Submodule.ker_mkQ,add_comm] at he
  exact he

theorem width (h : Stable U W B) (j : ℕ) :
    drop U W B j = finrank F (room U (level U W B j) B) - finrank F B := by
  have he := room_rank U (level U W B j) B
  rw [← next h.small] at he
  have := Submodule.finrank_mono (h.nested (j+1)).le
  rw [drop]
  omega

theorem max_drop (h : Stable U W B) (j : ℕ) : drop U W B j ≤ drop U W B 0 := by
  rw [width h,width h,level_zero h.le]
  apply Nat.sub_le_sub_right
  apply Submodule.finrank_mono
  apply inf_le_inf_right
  apply sup_le _ h.le
  rintro _ ⟨v,hv,rfl⟩
  exact h.big.power j v hv

theorem decrease_base (hw : Fixed U W) (h : B ≤ C) (j : ℕ) :
    drop U W C j ≤ drop U W B j := by
  have hs (k) : finrank F (level U W C k) + finrank F ↥(level U W B k ⊓ C) =
      finrank F (level U W B k) + finrank F C := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq (level U W B k) C
    rwa [show level U W B k ⊔ C = level U W C k by
      rw [level,level,sup_assoc,sup_eq_right.mpr h]] at he
  have := Submodule.finrank_mono (inf_le_inf_right C (decreases hw B j))
  have := hs j
  have := hs (j+1)
  unfold drop
  omega

theorem telescope (h : Stable U W B) (m : ℕ) :
    (∑ j ∈ Finset.range m, drop U W B j) + finrank F (level U W B m) = finrank F W := by
  induction m with
  | zero => rw [level_zero h.le]; simp
  | succ m ih =>
    rw [Finset.sum_range_succ,add_assoc,drop,Nat.sub_add_cancel
      (Submodule.finrank_mono (decreases h.big B m))]
    exact ih

end HilbertQuarter.PowerProfile
