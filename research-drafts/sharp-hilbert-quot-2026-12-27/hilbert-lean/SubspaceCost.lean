import Descent

/-!
# Counting the parameters of a subspace, independently of its chart
-/
noncomputable section
namespace HilbertQuarter.Plucker
open Matrix Parameters
open scoped Cardinal
variable {K L I J T : Type} [Field K] [Field L] [Algebra K L]
    [Fintype I] [DecidableEq I]

def pivots (W : Submodule L (I → L)) : Finset I := Classical.choose (separates W)

def basis (W : Submodule L (I → L)) : Matrix I (pivots W) L :=
  Classical.choose (Classical.choose_spec (separates W))

theorem pivot_basis (W : Submodule L (I → L)) : rows Subtype.val (basis W) = 1 :=
  (Classical.choose_spec (Classical.choose_spec (separates W))).1

@[simp] theorem space_basis (W : Submodule L (I → L)) : space (basis W) = W :=
  (Classical.choose_spec (Classical.choose_spec (separates W))).2

abbrev code (W : Submodule L (I → L)) := entries (basis W)

variable (K) in
def cost (W : Submodule L (I → L)) := count K (code W)

variable (K) in
abbrev fieldOf (W : Submodule L (I → L)) := generated K (code W)

theorem over_iff (E : IntermediateField K L) (W : Submodule L (I → L)) :
    Defined E W ↔ ∀ i, code W i ∈ E := by
  have h := defined_iff E (pivot_basis W)
  rw [space_basis] at h
  exact h.trans ⟨fun h ⟨i,j⟩ => h i j,fun h i j => h (i,j)⟩

theorem over (K : Type) [Field K] [Algebra K L] (W : Submodule L (I → L)) :
    Defined (fieldOf K W) W := (over_iff _ W).mpr (mem K (code W))

theorem of_defined {E : IntermediateField K L} {W : Submodule L (I → L)}
    (h : Defined E W) : cost K W ≤ Algebra.trdeg K E := by
  have le : fieldOf K W ≤ E := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (over_iff E W).mp h i)
  rw [cost,field_count]
  exact trdeg_le_of_injective (IntermediateField.inclusion le)
    (IntermediateField.inclusion le).injective

theorem rational_cost {W : Submodule L (I → L)} {x : T → L}
    (h : Defined (generated K x) W) : cost K W ≤ count K x :=
  rational ((over_iff _ W).mp h)

theorem cost_space (K : Type) [Field K] [Algebra K L] [Fintype J] [DecidableEq J]
    {p : J → I} {V : Matrix I J L} (hp : rows p V = 1) :
    cost K (space V) = count K (entries V) := by
  apply le_antisymm
  · exact rational_cost (defined_range fun i j => mem K (entries V) (i,j))
  · apply rational
    rintro ⟨i,j⟩
    exact (defined_iff _ hp).mp (over K (space V)) i j

theorem cost_le (K : Type) [Field K] [Algebra K L] [Fintype J]
    (V : Matrix I J L) : cost K (space V) ≤ count K (entries V) :=
  rational_cost (defined_range fun i j => mem K (entries V) (i,j))

theorem cost_zero {W : Submodule L (I → L)} (h : Defined (⊥ : IntermediateField K L) W) :
    cost K W = 0 := by
  have hd : Defined (generated K (fun i : Empty => (i.elim : L))) W := by
    rw [over_iff]
    exact fun i => bot_le (a := generated K (fun i : Empty => (i.elim : L)))
      ((over_iff _ W).mp h i)
  apply le_antisymm _ zero_le
  simpa using (rational_cost hd).trans (Parameters.bound K _)

theorem tower (K : Type) [Field K] [Algebra K L] (W : Submodule L (I → L)) (x : T → L) :
    cost K W ≤ count K x + cost (generated K x) W := by
  rw [cost,cost,← merge]
  exact rational (merge_right K x (code W))

theorem tower_over (K : Type) [Field K] [Algebra K L]
    (W : Submodule L (I → L)) (E : IntermediateField K L) :
    cost K W ≤ Algebra.trdeg K E + cost E W := by
  let S := (fieldOf E W).restrictScalars K
  have hd : Defined S W := (over_iff _ _).mpr fun i => mem E (code W) i
  have he := of_defined hd
  change cost K W ≤ Algebra.trdeg K (fieldOf E W) at he
  rwa [← trdeg_add_eq K E (A := fieldOf E W),← field_count] at he

theorem cost_finite (K : Type) [Field K] [Algebra K L] (W : Submodule L (I → L)) :
    cost K W < Cardinal.aleph0 := Parameters.finite K (code W)


theorem grassmann (K : Type) [Field K] [Algebra K L] (W : Submodule L (I → L)) :
    cost K W ≤ ↑((Fintype.card I - Module.finrank L W) * Module.finrank L W) := by
  let s := pivots W
  let x := fun a : (↥(sᶜ) × ↥s) => basis W a.1 a.2
  have h : cost K W ≤ count K x := by
    apply rational
    rintro ⟨i,j⟩
    by_cases hi : i ∈ s
    · have e : code W (i,j) = if (⟨i,hi⟩ : s) = j then 1 else 0 := by
        change rows Subtype.val (basis W) ⟨i,hi⟩ j = _
        rw [pivot_basis,Matrix.one_apply]
      rw [e]
      split <;> simp
    · exact mem K x (⟨i,Finset.mem_compl.mpr hi⟩,j)
  have hd : Module.finrank L W = s.card := by
    have e := dim (pivot_basis W)
    rw [space_basis,Fintype.card_coe] at e
    exact e
  refine h.trans ((Parameters.bound K x).trans ?_)
  rw [Cardinal.mk_fintype,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,
    Finset.card_compl,hd]

end HilbertQuarter.Plucker
