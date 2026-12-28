import PlaneActions

/-!
# The flagged estimate for an arbitrary finite list of branches

Each unordered pair of different summands is charged exactly once.
The length used for the proof is absent from the parameter bound.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join ChainCost Plucker
variable {K F : Type} [Field K] [Field F] [Algebra K F] {P : List (Ray K)} {h : ℕ}

theorem padded_first {i : Ray K} {A : Submodule F (Str F i.len)}
    (hi : h+1 ≤ i.m) (ha : ∀ v, (i.x F ^ h) v ∈ A) :
    LinearMap.ker (i.x F) ≤ A.map (i.x F ^ (i.m-h-1)) := by
  intro y hy
  obtain ⟨v,hv⟩ := i.padded F (show (i.m-h-1)+h+1 ≤ i.m by omega) hy
  rw [pow_add,mul_apply_eq_comp] at hv
  exact ⟨_,ha v,hv⟩

theorem add_branch (i : Ray K) (P : List (Ray K)) (hp : Ready h (i :: P))
    {W : Submodule F (Fin i.len ⊕ Pts P → F)} {C : ℕ → Submodule F (Fin i.len ⊕ Pts P → F)}
    (hw : ∀ v, (block (i.x F) (primaryAction F P) ^ h) v ∈ W)
    (hc : Full W (block (i.x F) (primaryAction F P)) (block (i.u F) (secondary F P)) C)
    (rest : ∀ {B : Submodule F (Ambient F P)} {D},
      (∀ v, (primaryAction F P ^ h) v ∈ B) → Full B (primaryAction F P) (secondary F P) D →
      book K D ≤ ↑(planeFee P)) :
    book K C ≤ ↑(planeFee (i :: P)) := by
  obtain ⟨hi,hj,ht⟩ := ready_cons.mp hp
  rw [block_pow] at hw
  have ha (v) : (i.x F ^ h) v ∈ proj W :=
    ⟨_,hw (pair v 0),rfl⟩
  have hb (v) : (primaryAction F P ^ h) v ∈ inter W := by
    have hz := hw (vertical v)
    rw [block_vert] at hz
    exact hz
  have he : Covers W (i.x F) := by
    intro v hv
    obtain ⟨x,hx⟩ := i.padded F hi hv
    have hv' := hw (pair x 0)
    have heq : block (i.x F ^ h) (primaryAction F P ^ h) (pair x 0) = pair v 0 :=
      Join.ext hx (by simp)
    rwa [heq] at hv'
  obtain ⟨h1,h2⟩ := hc.parts he
  have hlen (j) (hj' : j ∈ P) : j.m ≤ i.m-h-1 := by have := (hj _ hj').1; omega
  have hnil := plane_end F hlen
  have hr := plane_rat F P
  apply (hc.bound K (padded_first hi ha) hnil (i.x_rat F) hr.1 (i.u_rat F) hr.2
    (i.commute F) (plane_comm F P)).trans
  rw [planeFee,Nat.cast_add,Nat.cast_add]
  refine add_le_add (add_le_add ?_ (rest hb h2)) ?_
  · exact single K i.ha (Nat.le_mul_of_pos_left _ (by omega)) i.cop (i.nonzero F)
      (i.x_rat F) h1
  · exact Nat.cast_le.mpr (all_cross i hj h1.stable.1 h1.stable.2 ha)

theorem one_plane (hp : Ready h P)
    {W : Submodule F (Ambient F P)} {C : ℕ → Submodule F (Ambient F P)}
    (hw : ∀ v, (primaryAction F P ^ h) v ∈ W) (hc : Full W (primaryAction F P) (secondary F P) C) :
    book K C ≤ ↑(planeFee P) := by
  induction P with
  | nil =>
    let z := fun i : Empty => (i.elim : F)
    have hh (t) : Defined (Parameters.generated K z) (C t) := by
      intro f v hv
      have ht : f ∘ v = v := by
        change (f ∘ (v : Empty → F) : Empty → F) = _
        exact Subsingleton.elim _ _
      rwa [ht]
    simpa [planeFee] using (record hh).trans (Parameters.bound K z)
  | cons i P ih =>
    exact add_branch i P hp hw hc fun hb hC => ih (ready_cons.mp hp).2.2 hb hC

end HilbertQuarter.Branch
