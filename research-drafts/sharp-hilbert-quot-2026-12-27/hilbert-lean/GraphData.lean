import ScalarEntries
import Join

/-!
# Recording a simultaneous graph modulo a family of vertical spaces

Only the image of the graph matrix in the quotient by maps preserving
the prescribed steps needs to be counted.
-/
noncomputable section
namespace HilbertQuarter.Join
open Plucker Parameters Invariant Matrix
variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]
   [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Maps (L I J : Type) [Field L] := (I → L) →ₗ[L] (J → L)
abbrev Places (A : T → Submodule L (I → L)) (J : Type) := Σ t, ↥(pivots (A t)) × J

variable (A : T → Submodule L (I → L)) (B : T → Submodule L (J → L))

def readGraph : Maps L I J →ₗ[L] (Places A J → L) where
  toFun Z p := remainder (B p.1) (Z ((Plucker.basis (A p.1)).col p.2.1)) p.2.2
  map_add' Z Y := by ext; simp
  map_smul' z Z := by ext; simp

omit [Fintype J] [DecidableEq J] in
theorem on_columns {V : Submodule L (I → L)} {U : Submodule L (J → L)} {Z : Maps L I J}
    (h : ∀ j, Z ((Plucker.basis V).col j) ∈ U) : V ≤ U.comap Z :=
  (space_basis V).ge.trans (space_le h)

theorem read_zero (Z : Maps L I J) :
    readGraph A B Z = 0 ↔ ∀ t, A t ≤ (B t).comap Z := by
  constructor
  · intro h t
    apply on_columns
    intro i
    exact remainder_zero.mp (funext fun j => congrFun h ⟨t,i,j⟩)
  · intro h
    funext p
    exact congrFun (remainder_zero.mpr (show Z _ ∈ B p.1 from
      h p.1 ((space_basis _).le (column _ p.2.1)))) p.2.2

variable {A B} {E : IntermediateField K L} {Z : Maps L I J}

theorem read_entries (ha : ∀ t, Defined E (A t)) (hb : ∀ t, Defined E (B t))
    (f : L →ₗ[E] L) (Z : Maps L I J) :
    readGraph A B (onEntries f Z) = f ∘ readGraph A B Z := by
  funext p
  let v := (Plucker.basis (A p.1)).col p.2.1
  have hv (i) : v i ∈ E := (ha _).entry i _
  change remainder (B p.1) (onEntries f Z v) p.2.2 = f (remainder (B p.1) (Z v) p.2.2)
  rw [entries_apply f Z hv]
  exact congrFun ((hb _).commute_remainder f _).symm _

variable {C : T → Submodule L (I ⊕ J → L)}

theorem recover (h : ∀ t, Splits (C t) Z)
    (ha : ∀ t, Defined E (proj (C t))) (hb : ∀ t, Defined E (inter (C t)))
    (hz : ∀ i, readGraph (proj ∘ C) (inter ∘ C) Z i ∈ E) :
    ∀ t, Defined E (C t) := by
  intro t f v hv
  have h' := (h t).test v |>.mp hv
  have hv' : left (f ∘ v) ∈ proj (C t) := ha t f _ h'.1
  apply ((h t).test _).mpr
  refine ⟨hv',?_⟩
  have hh : proj (C t) ≤ (inter (C t)).comap
      ((remainder (inter (C t))).comp Z - Z) := by
    intro a _
    change remainder (inter (C t)) (Z a) - Z a ∈ inter (C t)
    simpa only [neg_sub] using (inter (C t)).neg_mem (residual _ (Z a))
  let R := (remainder (inter (C t))).comp Z
  have hr (a) (had : a ∈ proj (C t)) : f ∘ R a = R (f ∘ a) := by
    let V := proj (C t)
    let M := Matrix.of fun j i => R ((Plucker.basis V).col i) j
    have hm (j i) : M j i ∈ E := hz ⟨t,i,j⟩
    have eq : M.mulVecLin = R.comp (Plucker.basis V).mulVecLin := by
      apply (Pi.basisFun L ↥(pivots V)).ext
      intro i
      rw [Pi.basisFun_apply,LinearMap.comp_apply,Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
      rfl
    obtain ⟨x,hx⟩ := (space_basis V).ge had
    rw [← hx,Matrix.mulVecLin_apply,commute_matrix (X := Plucker.basis V) (ha t).entry]
    have hu (y) : R (Plucker.basis V *ᵥ y) = M *ᵥ y := LinearMap.congr_fun eq.symm y
    rw [hu,hu]
    exact commute_matrix hm f x
  have h₀ : R (left v) - Z (left v) ∈ inter (C t) := hh h'.1
  have h₁ : right v - R (left v) ∈ inter (C t) := by
    simpa only [sub_sub_sub_cancel_right] using (inter (C t)).sub_mem h'.2 h₀
  have h₂ := hb t f _ h₁
  have he : f ∘ (right v - R (left v)) = right (f ∘ v) - R (left (f ∘ v)) := by
    rw [show left (f ∘ v) = f ∘ left v from rfl,← hr _ h'.1]
    exact funext fun _ => map_sub f _ _
  rw [he] at h₂
  have h₃ : R (left (f ∘ v)) - Z (left (f ∘ v)) ∈ inter (C t) := hh hv'
  simpa only [sub_add_sub_cancel] using (inter (C t)).add_mem h₂ h₃


open ChainCost

/-- The last summand counts graph parameters for all steps together. -/
theorem graph_bound (K : Type) [Field K] [Algebra K L]
    (h : ∀ t, Splits (C t) Z) (H : Submodule L (Maps L I J))
    (hc : ∀ E : IntermediateField K L, (∀ t, Defined E (proj (C t))) →
      (∀ t, Defined E (inter (C t))) → ∀ f : L →ₗ[E] L, onEntries f Z ∈ H) :
    book K C ≤ book K (proj ∘ C) + book K (inter ∘ C) +
      ↑(Module.finrank L (H.map (readGraph (proj ∘ C) (inter ∘ C)))) := by
  let A := proj ∘ C
  let B := inter ∘ C
  let y := Sum.elim (data A) (data B)
  let x := readGraph A B Z
  have hA : ∀ t, Defined (generated K y) (A t) :=
    (ChainCost.over_iff _).mpr (merge_left K (data A) (data B))
  have hB : ∀ t, Defined (generated K y) (B t) :=
    (ChainCost.over_iff _).mpr (merge_right K (data A) (data B))
  have he : book K C ≤ count K (Sum.elim y x) := by
    apply record
    apply recover h _ _ (merge_right K y x)
    · apply (ChainCost.over_iff (C := A) _).mpr
      exact fun i => merge_left K y x (.inl i)
    · apply (ChainCost.over_iff (C := B) _).mpr
      exact fun i => merge_left K y x (.inr i)
  rw [merge] at he
  refine he.trans (add_le_add (merge_le K (data A) (data B)) ?_)
  apply Parameters.linear
  intro f
  exact ⟨_,hc _ hA hB f,read_entries hA hB f Z⟩

end HilbertQuarter.Join
