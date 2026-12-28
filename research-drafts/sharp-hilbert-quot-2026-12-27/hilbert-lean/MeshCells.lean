import MeshRectangles

/-!
# Monotone subdivisions of bands
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Sample Branch
variable {U J L : Type} [DecidableEq U] {e n : ℕ} {s : Finset (Idx U e n)}

def exponents (x : Idx U e n) : U → ℕ := fun i => (x.2 i).val

omit [DecidableEq U] in
theorem exponents_inj {x y : Idx U e n} (hp : x.1 = y.1)
    (h : exponents x = exponents y) : x = y :=
  Prod.ext hp (funext fun i => Fin.ext (congrFun h i))

omit [DecidableEq U] in
theorem below_iff {x y : Idx U e n} :
    Below x y ↔ x.1 = y.1 ∧ exponents x ≤ exponents y :=
  Iff.rfl

theorem exponents_up (x : Idx U e n) (u : U) (h : (x.2 u).val+1 < n) :
    exponents (up x u h) = raise (exponents x) u := by
  funext i
  by_cases hi : i = u <;> simp [up,Box.set,exponents,Sample.raise,hi]

theorem below_up (x : Idx U e n) (u : U) (h : (x.2 u).val+1 < n) :
    Below x (up x u h) := by
  rw [below_iff,exponents_up]
  exact ⟨rfl,le_raise _ _⟩

structure Cells (J : Type) (s : Finset (Idx U e n)) where
  owner : s → J
  potential : s → ℕ
  pos : ∀ {x y}, owner x = owner y → x.val.1 = y.val.1
  mono : ∀ {x y}, Below x.val y.val → potential x ≤ potential y
  same : ∀ {x y}, Below x.val y.val → (potential x = potential y ↔ owner x = owner y)

namespace Cells
variable (P : Cells J s)

def terms : s → Term J U := fun x => (P.owner x,exponents x.val)

omit [DecidableEq U] in
theorem injective : Function.Injective P.terms := by
  intro x y h
  exact Subtype.ext (exponents_inj (P.pos (congrArg Prod.fst h)) (congrArg Prod.snd h))

def posCells (s : Finset (Idx U e n)) : Cells (Fin e) s :=
  { owner := fun x => x.val.1
    potential := fun _ => 0
    pos := id
    mono := fun _ => le_rfl
    same := fun h => ⟨fun _ => h.1,fun _ => rfl⟩ }


omit [DecidableEq U] in
theorem convex (hs : ∀ {x y z}, x ∈ s → z ∈ s → Below x y → Below y z → y ∈ s) :
    Sample.Convex P.terms := by
  intro j β hb y hy hl
  obtain ⟨x,hx,he⟩ := hb
  have hp : x.val.1 = y.val.1 := P.pos (hx.trans hy.symm)
  have hh (i : U) : β i < n := (hl i).trans_lt (y.val.2 i).isLt
  let v : Idx U e n := (x.val.1,fun i => ⟨β i,hh i⟩)
  have h1 : Below x.val v := ⟨rfl,he⟩
  have h2 : Below v y.val := ⟨hp,hl⟩
  let z : s := ⟨v,hs x.property y.property h1 h2⟩
  have h3 : P.potential x = P.potential y := (P.same (h1.trans h2)).mpr (hx.trans hy.symm)
  have h4 : P.potential x = P.potential z :=
    (P.mono h1).antisymm ((P.mono h2).trans_eq h3.symm)
  exact ⟨z,Prod.ext (((P.same h1).mp h4).symm.trans hx) rfl⟩

theorem incidence (u : U) (x y : s) :
    P.terms x = Sample.next (P.terms y) u ↔
      P.potential x = P.potential y ∧ ∃ h, x.val = up y.val u h := by
  constructor
  · intro h
    have he : P.owner x = P.owner y := congrArg Prod.fst h
    have hv : exponents x.val = raise (exponents y.val) u := congrArg Prod.snd h
    have hk : (y.val.2 u).val + 1 < n := by
      have hl := congrFun hv u
      simp only [Sample.raise,Function.update_self] at hl
      exact hl ▸ (x.val.2 u).isLt
    have hu : x.val = up y.val u hk := exponents_inj (P.pos he) (hv.trans (exponents_up _ _ _).symm)
    have ht := below_up y.val u hk
    rw [← hu] at ht
    exact ⟨((P.same ht).mpr he.symm).symm,⟨hk,hu⟩⟩
  · rintro ⟨h,hk,he⟩
    have ht := below_up y.val u hk
    rw [← he] at ht
    have hv := congrArg exponents he
    exact Prod.ext ((P.same ht).mp h.symm).symm (hv.trans (exponents_up _ _ _))



section Refinement
open Finset
variable [Fintype U]

def refineBy (f : s → L) (v : s → ℕ)
    (hv : ∀ {x y}, Below x.val y.val → P.owner x = P.owner y → v x ≤ v y)
    (he : ∀ {x y}, Below x.val y.val → P.owner x = P.owner y → (v x = v y ↔ f x = f y)) :
    Cells (J × L) s where
  owner x := (P.owner x,f x)
  potential x := (univ.sup v + 1)*P.potential x + v x
  pos h := P.pos (congrArg Prod.fst h)
  mono {x y} h := by
    rcases (P.mono h).eq_or_lt with eq | lt
    · exact Nat.add_le_add (by rw [eq]) (hv h ((P.same h).mp eq))
    · let M := univ.sup v + 1
      have hx : v x < M := Nat.lt_succ_of_le (le_sup (mem_univ x))
      change M*P.potential x + v x ≤ M*P.potential y + v y
      have hh := Nat.mul_le_mul_left M (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at hh
      exact (Nat.add_lt_add_left hx _).le.trans hh |>.trans (Nat.le_add_right _ _)
  same {x y} h := by
    constructor
    · intro hh
      let M := univ.sup v + 1
      change M * P.potential x + v x = M * P.potential y + v y at hh
      have ht (z : s) : (M * P.potential z + v z) / M = P.potential z := by
        have hm : 0 < M := Nat.succ_pos _
        rw [Nat.mul_add_div hm,Nat.div_eq_of_lt (Nat.lt_succ_of_le (le_sup (mem_univ z)))]
        simp
      have h0 : P.potential x = P.potential y := (ht x).symm.trans
        ((congrArg (· / M) hh).trans (ht y))
      have ho := (P.same h).mp h0
      exact Prod.ext ho ((he h ho).mp (by rw [h0] at hh; omega))
    · intro hh
      have h0 : P.owner x = P.owner y := congrArg Prod.fst hh
      change _ * P.potential x + v x = _ * P.potential y + v y
      rw [(P.same h).mpr h0,(he h h0).mpr (congrArg Prod.snd hh)]

def byCoordinates (P : Cells J s) [Fintype L] (f : L → s → ℕ)
    (h : ∀ k {x y}, Below x.val y.val → P.owner x = P.owner y → f k x ≤ f k y) :
    Cells (J × (L → ℕ)) s :=
  P.refineBy (fun x k => f k x) (fun x => ∑ k, f k x)
    (fun hxy he => sum_le_sum fun i _ => h i hxy he)
    (fun hxy he => ⟨fun eq => funext fun i =>
      (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h i hxy he)).mp eq i (mem_univ i),
      fun eq => sum_congr rfl fun i _ => congrFun eq i⟩)

end Refinement


section Costs
open Invariant
variable [Fintype U] [Fintype J] [DecidableEq J]

structure Data where
  weights : J → U → ℕ
  height : J → ℕ
  copies : J → ℕ
  slopes : Keys copies → Slope
  side : Keys copies → Bool
  positive : ∀ j i, 0 < weights j i
  fits : Fits P.terms weights height
  enough : Capacity P.terms weights height copies
  allowed : ∀ i, Allowed (weights i.1) (slopes i) (side i)

theorem cost (K : Type) [Field K] [Infinite K]
    (hs : ∀ {x y z}, x ∈ s → z ∈ s → Below x y → Below y z → y ∈ s)
    (D : P.Data) :
    Bound (Band.cut s (Box.nil K U e n)) ↑(total D.slopes D.side / 2) := by
  have h : Filtered (Band.cut s (Box.nil K U e n)) P.potential (fun _ => 0) (fun _ => 0) := by
    intro u x y hx
    by_cases h : (y.val.2 u).val + 1 < n
    · have he : x.val = up y.val u h := by
        by_contra hn
        unfold up at hn
        simp [Band.cut,Box.nil,Box.shift,Box.column,h,hn] at hx
      have ht := below_up y.val u h
      rw [← he] at ht
      exact P.mono ht
    simp [Band.cut,Box.nil,Box.shift,Box.column,h] at hx
  apply filtered_bound h
  have he : initial (Band.cut s (Box.nil K U e n)) P.potential (fun _ => 0) (fun _ => 0) =
      edges K P.terms := by
    funext u
    ext x y
    simp only [initial,Matrix.of_apply,Nat.add_zero,edges,P.incidence]
    by_cases ht : (y.val.2 u).val + 1 < n
    · simp [Band.cut,Box.nil,Box.shift,Box.column,ht,Pi.single_apply,up,ite_and]
    simp [Band.cut,Box.nil,Box.shift,Box.column,ht]
  rw [he]
  exact pieces K P.injective (P.convex hs) D.positive D.fits D.enough D.allowed

end Costs

end Cells
end HilbertQuarter.Mesh
