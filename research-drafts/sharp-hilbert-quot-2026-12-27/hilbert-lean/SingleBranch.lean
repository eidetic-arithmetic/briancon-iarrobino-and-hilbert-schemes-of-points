import StringConductor

/-!
# A flagged single branch, with no error on a smooth branch
-/
noncomputable section
namespace HilbertQuarter.Branch
open Join Plucker ChainCost Module
variable {F K : Type} [Field F] [Field K] [Algebra K F]
  {N a d : ℕ} {c : F} {W : Submodule F (Str F N)} {C : ℕ → Submodule F (Str F N)}

def error (a d : ℕ) : ℕ := if d = 1 then 0 else (a*d)^2 + a^2

theorem tail_over (E : IntermediateField K F) (N k : ℕ) : Defined E (tail F N k) := by
  intro f v hv i hi
  exact (congrArg f (hv i hi)).trans (map_zero f)

theorem smooth_flag (K : Type) [Field K] [Algebra K F]
    (h : ∀ t, Fixed (shift N 1) (C t)) : book K C = 0 := by
  let z : Empty → F := fun i => i.elim
  have hh (t) : Defined (Parameters.generated K z) (C t) := by
    obtain ⟨k,he⟩ := exact_tail (h t)
    rw [he]
    exact tail_over _ _ _
  apply le_antisymm _ zero_le
  simpa using (record hh).trans (Parameters.bound K z)

theorem width (hc : c ≠ 0) (ha : a ≤ N) (W : Submodule F (Str F N)) :
    finrank F W - finrank F (W.map (scaled N a c)) ≤ a := by
  have hr := LinearIndex.rank_null W (scaled N a c)
  rw [ker_scaled hc] at hr
  have h := Submodule.finrank_mono (show W ⊓ tail F N (N-a) ≤ tail F N (N-a) from inf_le_right)
  rw [tail_rank ha] at h
  omega

theorem single (K : Type) [Field K] [Algebra K F] (ha : 0 < a) (hl : a ≤ N)
    (hg : Nat.Coprime a d) (hc : c ≠ 0) (hr : Invariant.Rational K (scaled N a c))
    (h : Full W (scaled N a c) (shift N d) C) : book K C ≤ ↑(error a d) := by
  by_cases hd : d = 1
  · subst d
    rw [smooth_flag K h.fixed]
    exact zero_le
  obtain ⟨hx,hu⟩ := h.stable
  obtain ⟨v,hv,he⟩ := covers (fun _ => all_shifts ha hg (unscale hx hc) hu)
  apply (h.budget K hr).trans
  rw [error,ite_eq_right hd,Nat.cast_add]
  exact add_le_add (window_cost K hv he)
    (Nat.cast_le.mpr (Nat.pow_le_pow_left (width hc hl W) 2))

end HilbertQuarter.Branch
