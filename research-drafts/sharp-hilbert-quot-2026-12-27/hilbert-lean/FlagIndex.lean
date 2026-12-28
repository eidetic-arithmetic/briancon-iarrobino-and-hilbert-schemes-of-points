import Commutator

/-!
# The flagged extension estimate on one plane

A single x-linear lift for all steps is enough. Its graph entries are
charged only to maps intertwining both actions on the top projection.
-/
noncomputable section
namespace HilbertQuarter.Join
open Module Invariant Plucker ChainCost
variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X U : End L (I → L)} {Y D : End L (J → L)}
  {A : T → Submodule L (I → L)} {B : T → Submodule L (J → L)}
  {M : Submodule L (I → L)}

def admissible (A : T → Submodule L (I → L)) (B : T → Submodule L (J → L))
    (M : Submodule L (I → L)) (X U : End L (I → L)) (Y D : End L (J → L)) :=
  intertwine M X Y ⊓ ⨅ t, transports (A t) (B t) U D

theorem index_bound (hu : Commute X U) (hd : Commute Y D) (hs : Fixed U M)
    (hm : ∀ t, A t ≤ M) (ha : ∀ t, Fixed U (A t)) (hb : ∀ t, Fixed D (B t)) :
    finrank L ((admissible A B M X U Y D).map (readGraph A B)) ≤
      finrank L (common M X U Y D) := by
  let H := admissible A B M X U Y D
  let R := readGraph A B
  let P : Maps L I J →ₗ[L] (M →ₗ[L] (J → L)) := restrictTo M
  let Φ := bracket (inside U M hs) D
  have h0 (Z) (_ : Z ∈ H) (hz : P Z = 0) : R Z = 0 := by
    apply (read_zero _ _ _).mpr
    intro t a he
    change Z a ∈ B t
    rw [show Z a = 0 from LinearMap.congr_fun hz ⟨_,hm t he⟩]
    exact Submodule.zero_mem _
  have ht (Z) (hz : Z ∈ H) : ∃ Z' ∈ H, R Z' = 0 ∧ P Z' = Φ (P Z) := by
    have hp (t) : Z ∈ transports (A t) (B t) U D := (Submodule.mem_iInf _).mp hz.2 t
    refine ⟨bracket U D Z,⟨bracket_preserves hu hd hs hz.1,?_⟩,?_,rfl⟩
    · apply (Submodule.mem_iInf _).mpr
      intro t a he
      exact (B t).sub_mem (hb t _ (hp t _ he)) (hp t _ (ha t _ he))
    · exact (read_zero _ _ _).mpr (fun t _ he => hp t _ he)
  apply (LinearIndex.compare H P R Φ h0 ht).trans
  apply Submodule.finrank_mono
  rintro _ ⟨⟨Z,hz,rfl⟩,he⟩
  exact ⟨Z,⟨hz.1,fun a hw => LinearMap.congr_fun (show Φ (P Z) = 0 from he) ⟨a,hw⟩⟩,rfl⟩

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Fixed.components {C : Submodule L (I ⊕ J → L)}
    (hc : Fixed (block U D) C) : Fixed U (proj C) ∧ Fixed D (inter C) := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,hc v hv,rfl⟩
  · intro b hb
    change vertical (D b) ∈ C
    rw [← block_vert U]
    exact hc _ hb

theorem one_split (K : Type) [Field K] [Algebra K L] (rx : Rational K X) (ry : Rational K Y)
    (ru : Rational K U) (rd : Rational K D) (hu : Commute X U) (hd : Commute Y D)
    {C : T → Submodule L (I ⊕ J → L)} {Z : Maps L I J}
    (s : T) (hs : ∀ t, C t ≤ C s)
    (hc : ∀ t, Fixed (block U D) (C t)) (hz : ∀ t, Splits (C t) Z)
    (hex : Z ∈ intertwine (proj (C s)) X Y) :
    book K C ≤ book K (proj ∘ C) + book K (inter ∘ C) +
      ↑(finrank L (common (proj (C s)) X U Y D)) := by
  let H := admissible (proj ∘ C) (inter ∘ C) (proj (C s)) X U Y D
  apply (graph_bound K hz H ?_).trans
  · apply add_le_add le_rfl
    exact Nat.cast_le.mpr (index_bound hu hd (hc s).components.1 (fun t => proj_mono (hs t))
      (fun t => (hc t).components.1) (fun t => (hc t).components.2))
  · intro E ha hb f
    refine ⟨transport_entries rx ry (ha s) Defined.bot hex f,(Submodule.mem_iInf _).mpr fun t => ?_⟩
    exact transport_entries ru rd (ha t) (hb t) ((hz t).transports (hc t)) f

end HilbertQuarter.Join
