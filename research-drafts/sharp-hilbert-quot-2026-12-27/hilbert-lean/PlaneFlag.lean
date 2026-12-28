import PaddedLift

/-!
# A finite flagged split of a plane of branches

The two length conditions ensure exactness at the bottom of the flag
and give an x-linear representative for the entire extension.
-/
noncomputable section
namespace HilbertQuarter.Join
open Module Plucker ChainCost Invariant
variable {F V K I J : Type} [Field F] [Field K] [Algebra K F] [AddCommGroup V] [Module F V]

structure Full (W : Submodule F V) (X U : End F V) (C : ℕ → Submodule F V) : Prop where
  start : C 0 = W.map X
  mono : Monotone C
  last : ∃ s, C s = W
  le : ∀ t, C t ≤ W
  step : ∀ t, finrank F (C (t+1)) ≤ finrank F (C t) + 1
  fixed : ∀ t, Fixed U (C t)

theorem Full.stable {X U : End F V} {W : Submodule F V} {C : ℕ → Submodule F V}
    (h : Full W X U C) : Fixed X W ∧ Fixed U W := by
  obtain ⟨s,hs⟩ := h.last
  exact ⟨fun v hv => h.le 0 ((h.start.ge) (show X v ∈ W.map X from ⟨_,hv,rfl⟩)),
    hs ▸ h.fixed s⟩

variable {X U : End F (I → F)} {Y D : End F (J → F)}
  {W : Submodule F (I ⊕ J → F)} {C : ℕ → Submodule F (I ⊕ J → F)}

def Covers (W : Submodule F (I ⊕ J → F)) (X : End F (I → F)) :=
  ∀ a, X a = 0 → pair a 0 ∈ W

theorem proj_map (W : Submodule F (I ⊕ J → F)) (X : End F (I → F)) (Y : End F (J → F)) :
    proj (W.map (block X Y)) = (proj W).map X := by
  ext a
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,projects hv,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,rfl⟩

theorem inter_map (h : Covers W X) (Y : End F (J → F)) :
    inter (W.map (block X Y)) = (inter W).map Y := by
  ext b
  constructor
  · rintro ⟨v,hv,he⟩
    have hl : X (left v) = 0 := congrArg left he
    have hr : Y (right v) = b := congrArg right he
    have hv' : vertical (right v) = v - pair (left v) (0 : J → F) :=
      Join.ext (by simp) (by simp)
    exact ⟨right v,show vertical (right v) ∈ W by rw [hv']; exact W.sub_mem hv (h _ hl),hr⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨vertical a,ha,block_vert _ _ _⟩

variable [Fintype I] [Fintype J]

theorem Full.parts (h : Full W (block X Y) (block U D) C) (hc : Covers W X) :
    Full (proj W) X U (proj ∘ C) ∧ Full (inter W) Y D (inter ∘ C) := by
  obtain ⟨s,hs⟩ := h.last
  have he (t) : finrank F (proj (C (t+1))) ≤ finrank F (proj (C t)) + 1 ∧
      finrank F (inter (C (t+1))) ≤ finrank F (inter (C t)) + 1 := by
    have := h.step t
    have := dims (C t)
    have := dims (C (t+1))
    have := Submodule.finrank_mono (proj_mono (h.mono (show t ≤ t+1 by omega)))
    have := Submodule.finrank_mono (inter_mono (h.mono (show t ≤ t+1 by omega)))
    omega
  exact ⟨⟨by rw [Function.comp_apply,h.start,proj_map],fun _ _ lt => proj_mono (h.mono lt),
    ⟨s,congrArg proj hs⟩,fun t => proj_mono (h.le t),fun t => (he t).1,
    fun t => (h.fixed t).components.1⟩,
    ⟨by rw [Function.comp_apply,h.start,inter_map hc],fun _ _ lt => inter_mono (h.mono lt),
    ⟨s,congrArg inter hs⟩,fun t => inter_mono (h.le t),fun t => (he t).2,
    fun t => (h.fixed t).components.2⟩⟩

omit [Fintype I] [Fintype J] in
theorem Full.lift {m : ℕ} (h : Full W (block X Y) (block U D) C)
    (hk : LinearMap.ker X ≤ (proj W).map (X^m)) (hn : Y^m = 0) :
    ∃ Z ∈ intertwine (proj W) X Y, ∀ t, Splits (C t) Z := by
  obtain ⟨s,hs⟩ := h.last
  obtain ⟨Z,hZ⟩ := simultaneous C h.mono s (fun t => hs.symm ▸ h.le t)
  have hW : Splits W Z := hs ▸ hZ s
  have hx := h.stable.1.components.1
  have hy : Fixed Y (inter (C 0)) := by
    have hc : Fixed (block X Y) (C 0) := by
      intro v hv
      exact h.start.ge ⟨_,h.le 0 hv,rfl⟩
    exact hc.components.2
  have he (a) (ha : a ∈ proj W) : Y (Z a) - Z (X a) ∈ inter (C 0) := by
    have hw : block X Y (graph Z a) ∈ C 0 := h.start.ge ⟨_,hW a ha,rfl⟩
    exact (((hZ 0).test _).mp hw).2
  obtain ⟨T,ht,hT⟩ := straighten Z hx hy hk hn he
  refine ⟨T,ht,fun t a ha => ?_⟩
  exact ((hZ t).test _).mpr ⟨ha,inter_mono (h.mono (Nat.zero_le t)) (hT a)⟩

variable [DecidableEq I] [DecidableEq J]

theorem Full.bound (K : Type) [Field K] [Algebra K F] {m : ℕ}
    (h : Full W (block X Y) (block U D) C)
    (hk : LinearMap.ker X ≤ (proj W).map (X^m)) (hn : Y^m = 0)
    (rx : Rational K X) (ry : Rational K Y) (ru : Rational K U) (rd : Rational K D)
    (hu : Commute X U) (hd : Commute Y D) :
    book K C ≤ book K (proj ∘ C) + book K (inter ∘ C) +
      ↑(finrank F (common (proj W) X U Y D)) := by
  obtain ⟨s,hs⟩ := h.last
  obtain ⟨Z,hz,hZ⟩ := h.lift hk hn
  have hl (t) : C t ≤ C s := (h.le t).trans hs.ge
  rw [← hs] at hz ⊢
  exact one_split K rx ry ru rd hu hd s hl h.fixed hZ hz

end HilbertQuarter.Join
