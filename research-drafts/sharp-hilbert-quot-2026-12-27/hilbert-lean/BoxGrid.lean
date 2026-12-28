import PowerGrid
import BoxSparse

/-!
# Positionwise power grids and a cardinal bound on the outer approximation
-/
noncomputable section
namespace HilbertQuarter.Box
open PowerGrid
open scoped Classical
variable {U : Type} [Fintype U] [DecidableEq U] {e n : ℕ}

def fiber (O : Finset (Idx U e n)) (j : Fin e) := O.filter fun b => b.1 = j
abbrev size (O : Finset (Idx U e n)) (j : Fin e) := (fiber O j).card

omit [Fintype U] [DecidableEq U] in
theorem size_sum (O : Finset (Idx U e n)) : ∑ j, size O j = O.card :=
  (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm

theorem Down.product {O : Finset (Idx U e n)} (h : Down O) {b} (hb : b ∈ O) :
    ∏ i, ((b.2 i).val + 1) ≤ size O b.1 := by
  let T := (i : U) → Fin ((b.2 i).val+1)
  let f (x : T) : Idx U e n := (b.1,fun i => ⟨(x i).val,by
    have := (x i).isLt
    omega⟩)
  have hf (x : T) : f x ∈ fiber O b.1 := Finset.mem_filter.mpr
    ⟨h (y := b) ⟨rfl,fun i => (show (x i).val ≤ (b.2 i).val from Nat.le_of_lt_succ (x i).isLt)⟩ hb,rfl⟩
  have hi : Function.Injective (fun x => (⟨f x,hf x⟩ : fiber O b.1)) := by
    intro x y he
    exact funext fun i => Fin.ext (congrArg (fun a => (a.val.2 i).val) he)
  simpa [T,size,Fintype.card_pi] using Fintype.card_le_of_injective _ hi

omit [Fintype U] in
theorem Down.coordinate {O : Finset (Idx U e n)} (h : Down O) {b} (hb : b ∈ O) (i : U) :
    (b.2 i).val < size O b.1 := by
  let f (x : Fin ((b.2 i).val + 1)) : Idx U e n :=
    set b i ⟨x.val,by have := x.isLt; omega⟩
  have hf (x) : f x ∈ fiber O b.1 := by
    refine Finset.mem_filter.mpr ⟨h (y := b) ⟨rfl,fun j => ?_⟩ hb,rfl⟩
    by_cases hj : j = i
    · subst j
      simpa only [f,set,Function.update_self,Fin.le_def] using Nat.le_of_lt_succ x.isLt
    · simp [f,set,hj]
  have hi : Function.Injective (fun x => (⟨f x,hf x⟩ : fiber O b.1)) := by
    intro x y he
    exact Fin.ext (by simpa [f,set] using congrArg (fun a => (a.val.2 i).val) he)
  exact Nat.lt_of_succ_le (by simpa [size] using Fintype.card_le_of_injective _ hi)

variable (D : ℕ) [NeZero D] (O : Finset (Idx U e n))

def grid := Finset.univ.filter fun b : Idx U e n =>
  ∀ i, Test D (size O b.1) (b.2 i).val

theorem grid_size (j : Fin e) :
    size (grid D O) j ≤ (root D (size O j) + 2)^Fintype.card U := by
  let S := fiber (grid D O) j
  have H (b : S) : b.val.1 = j := (Finset.mem_filter.mp b.property).2
  have ht (b : S) (i : U) : Test D (size O j) (b.val.2 i).val := by
    rw [← H b]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp b.property).1).2 i
  choose f hf using fun b i => lookup_surj D _ (ht b i)
  have hi : Function.Injective f := by
    intro b c he
    apply Subtype.ext
    refine Prod.ext ((H b).trans (H c).symm) (funext fun i => Fin.ext ?_)
    rw [← hf b i,← hf c i,he]
  simpa only [S,size,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

variable {O}

theorem outer_lt (h : Down O) {b : Idx U e n} (hb : b ∈ outer O (grid D O)) (i : U) :
    (b.2 i).val < size O b.1 := by
  by_contra! hn
  let k : Fin n := ⟨size O b.1,hn.trans_lt (b.2 i).isLt⟩
  let z : Idx U e n := (b.1,fun j => if j = i then k else ⟨0,by omega⟩)
  have hg : z ∈ grid D O := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_⟩
    by_cases hj : j = i
    · simpa [z,hj,k] using endpoint D (size O b.1)
    · simpa [z,hj] using PowerGrid.zero D (size O b.1)
  have hz : Below z b := by
    refine ⟨rfl,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simpa [z,k,Fin.le_def] using hn
    · simp [z,hj,Fin.le_def]
  have hm := (Finset.mem_filter.mp hb).2 z hg hz
  have hh := h.coordinate hm i
  simp [z,k] at hh

variable (O)

def rounded (b : Idx U e n) : Idx U e n :=
  (b.1,fun i => ⟨root D (b.2 i).val ^ D,(lower D _).trans_lt (b.2 i).isLt⟩)

variable {O}

theorem round_mem (h : Down O) {b : Idx U e n} (hb : b ∈ outer O (grid D O)) :
    rounded D b ∈ O := by
  have hg : rounded D b ∈ grid D O := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun i => PowerGrid.down D (outer_lt D h hb i).le⟩
  exact (Finset.mem_filter.mp hb).2 _ hg ⟨rfl,fun i => Fin.mk_le_mk.mpr (lower D _)⟩

def shrink (b : Idx U e n) : Idx U e n :=
  (b.1,fun i => ⟨(b.2 i).val / 2^D,(Nat.div_le_self _ _).trans_lt (b.2 i).isLt⟩)

theorem shrink_mem (h : Down O) {b : Idx U e n} (hb : b ∈ outer O (grid D O)) :
    shrink D b ∈ O :=
  h (y := rounded D b) ⟨rfl,fun i => coarse D (b.2 i).val⟩ (round_mem D h hb)

theorem outer_card (h : Down O) :
    (outer O (grid D O)).card ≤ O.card * (2^D)^Fintype.card U := by
  let f (b : ↥(outer O (grid D O))) : ↥O × (U → Fin (2^D)) :=
    (⟨shrink D b.val,shrink_mem D h b.property⟩,
      fun i => ⟨(b.val.2 i).val % 2^D,Nat.mod_lt _ (by positivity)⟩)
  have hi : Function.Injective f := by
    intro b c he
    have he1 : shrink D b.val = shrink D c.val := congrArg (fun y => y.1.val) he
    have hc := congrArg Prod.fst he1
    refine Subtype.ext (Prod.ext hc (funext fun i => Fin.ext ?_))
    have hq : (b.val.2 i).val / 2^D = (c.val.2 i).val / 2^D :=
      congrArg (fun a => (a.2 i).val) he1
    have hr : (b.val.2 i).val % 2^D = (c.val.2 i).val % 2^D :=
      congrArg (fun a => (a.2 i).val) he
    exact (Nat.mod_add_div _ _).symm.trans ((show
      (b.val.2 i).val % 2^D + 2^D * ((b.val.2 i).val / 2^D) =
      (c.val.2 i).val % 2^D + 2^D * ((c.val.2 i).val / 2^D) from by rw [hr,hq]).trans (Nat.mod_add_div _ _))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi


theorem outer_product (h : Down O) {b : Idx U e n} (hb : b ∈ outer O (grid D O)) :
    ∏ i, ((b.2 i).val + 1) ≤ size O b.1 * (2^D)^Fintype.card U := by
  have hi (i : U) : (b.2 i).val + 1 ≤ (((shrink D b).2 i).val + 1) * 2^D :=
    Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
  refine (Finset.prod_le_prod (s := Finset.univ) fun i _ => hi i).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  exact Nat.mul_le_mul_right _ (h.product (shrink_mem D h hb))

/-- A single statement valid also when the upper rounding leaves the truncation. -/
theorem upper_out (h : Down O) {b : Idx U e n} (hb : b ∈ band O (grid D O))
    {y : Idx U e n} (hy : y ∈ O) (he : b.1 = y.1) :
    ¬ ∀ i, PowerGrid.ceil D (size O b.1) (b.2 i).val ≤ (y.2 i).val := by
  intro hall
  let z : Idx U e n := (b.1,fun i => ⟨PowerGrid.ceil D (size O b.1) (b.2 i).val,
    (hall i).trans_lt (y.2 i).isLt⟩)
  have hg : z ∈ grid D O :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => PowerGrid.up D _ _⟩
  have hx : Below b z :=
    ⟨rfl,fun i => ceil_ge D (outer_lt D h (Finset.mem_filter.mp hb).1 i).le⟩
  have hz : Below z y := ⟨he,hall⟩
  exact (Finset.mem_filter.mp hb).2 z hg hx (h hz hy)

end HilbertQuarter.Box
