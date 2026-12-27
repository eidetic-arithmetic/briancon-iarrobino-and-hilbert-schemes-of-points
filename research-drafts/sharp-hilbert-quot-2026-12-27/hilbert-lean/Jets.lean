import Chart
import Lower
namespace HilbertQuarter.Jets
open Chart Dimension Lower
variable {K T I : Type} [Lean.Grind.Field K]

/-- Border chart with fixed list of standard terms. Coordinates encode
the normal form of each nonstandard term, including the high zero rows. -/
structure Layout (T I : Type) where
  step : I → T → T
  std : T → Prop
  basis : List {x // std x}

abbrev Row (L : Layout T I) := {x // ¬ L.std x}
abbrev Col (L : Layout T I) := {x // L.std x}
abbrev Entry (L : Layout T I) := Row L × Col L

noncomputable def nf (L : Layout T I) (f : Entry L → K) (x : T) (c : Col L) : K := by
  classical
  exact if h : L.std x then (if x = c.val then 1 else 0) else f (⟨x,h⟩,c)

def sum : List K → K
| [] => 0
| a::l => a + sum l

theorem zero_sum {A : Type} (l : List A) (f : A → K) (h : ∀ x, f x = 0) :
    sum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,sum,h,ih]
    grind

def compatible (L : Layout T I) (f : Entry L → K) :=
  ∀ (r : Row L) (i : I) (c : Col L),
    nf L f (L.step i r.val) c =
      sum (L.basis.map fun s => f (r,s) * nf L f (L.step i s.val) c)

def bounded (L : Layout T I) (kill : T → Prop) (f : Entry L → K) :=
  compatible L f ∧ ∀ x, kill x → ∀ c, nf L f x c = 0

theorem free_rectangle (L : Layout T I) (u : Nat → K) (hu : Function.Injective u)
    (d : Nat) (slot : Fin d → Entry L) (inj : Function.Injective slot)
    (deep : T → Prop) (dropped : ∀ x, deep x → ¬ L.std x)
    (next : ∀ r : Row L, ∀ i, deep (L.step i r.val))
    (inactive : ∀ j, ¬ deep (slot j).1.val)
    (targets : ∀ j i, deep (L.step i (slot j).2.val)) :
    chain (basic (bounded (K := K) L deep)) d := by
  let indices := fun (n : Nat) (e : Entry L) => ∃ j : Fin d, j.val < n ∧ slot j = e
  apply affine_chain _ u hu d indices
  · rintro n _ e ⟨j,h,rfl⟩
    exact ⟨j,by omega,rfl⟩
  · intro i hi
    refine ⟨slot ⟨i,hi⟩, ⟨⟨i,hi⟩,by simp,rfl⟩,?_⟩
    rintro ⟨j,h,hj⟩
    have e := inj hj
    subst j
    exact (Nat.lt_irrefl i) h
  intro n _ f hf
  have hz (x : T) (hx : deep x) (c : Col L) : nf L f x c = 0 := by
    unfold nf
    rw [dite_eq_right (dropped x hx)]
    apply hf
    rintro ⟨j,_,he⟩
    exact inactive j (by rw [he]; exact hx)
  refine ⟨?_,hz⟩
  intro r i c
  rw [hz _ (next r i) c]
  symm
  apply zero_sum
  intro s
  by_cases h : indices n (r,s)
  · obtain ⟨j,_,he⟩ := h
    have ht := targets j i
    rw [he] at ht
    rw [hz _ ht c]
    grind
  · rw [hf _ h]
    grind

/-- Enumerate the monomials in each degree with the pure power in position
one first. Only that index may map to the next reserved pure power. -/
structure Grading (T I : Type) (m e : Nat) where
  step : I → T → T
  deg : T → Nat
  idx : T → Nat
  term : Nat → Nat → T
  degree : ∀ d j, j < e*layer m d → deg (term d j) = d
  index : ∀ d j, j < e*layer m d → idx (term d j) = j
  rise : ∀ i x, deg (step i x) = deg x + 1
  nonpure : ∀ i x, idx x ≠ 0 → idx (step i x) ≠ 0

variable {m e : Nat} (G : Grading T I m e)

def kept (d extra : Nat) (x : T) :=
  G.deg x < d ∨
  (G.deg x = d ∧ (G.idx x = 0 ∨ e*layer m d/2 < G.idx x)) ∨
  (G.deg x ≤ d + extra ∧ G.idx x = 0)

def high (d extra : Nat) (x : T) :=
  d < G.deg x ∧ (G.idx x ≠ 0 ∨ d+extra < G.deg x)

theorem half_chart (u : Nat → K) (hu : Function.Injective u)
    (d extra : Nat) (basis : List {x // kept G d extra x}) :
    chain (basic (bounded (K := K) (⟨G.step, kept G d extra,basis⟩ : Layout T I) (high G d extra)))
      (grass (e*layer m d)) := by
  let b := e*layer m d
  let w := b-1-b/2
  let L : Layout T I := ⟨G.step,kept G d extra,basis⟩
  have row (j : Fin (grass b)) : j.val / w < b/2 := by
    have h : j.val < b/2*w := j.isLt
    have hw : 0 < w := by
      by_cases z : w = 0
      · rw [z,Nat.mul_zero] at h; omega
      omega
    exact (Nat.div_lt_iff_lt_mul hw).mpr h
  have col (j : Fin (grass b)) : j.val % w < w := by
    apply Nat.mod_lt
    have h : j.val < b/2*w := j.isLt
    by_cases z : w = 0
    · rw [z,Nat.mul_zero] at h; omega
    omega
  let a := fun j : Fin (grass b) => j.val/w+1
  let c := fun j : Fin (grass b) => b/2+1+j.val%w
  have ar (j) : a j < e*layer m d := by
    have ht : j.val/w < (e*layer m d)/2 := row j
    unfold a; have hpos := Nat.zero_le (j.val/w); omega
  have cr (j) : c j < e*layer m d := by
    have ht : j.val%w < e*layer m d-1-e*layer m d/2 := col j
    unfold c b; omega
  have dr j := G.degree d _ (ar j)
  have ir j := G.index d _ (ar j)
  have dc j := G.degree d _ (cr j)
  have ic j := G.index d _ (cr j)
  have hr (j) : ¬ kept G d extra (G.term d (a j)) := by
    unfold kept; rw [dr,ir]; unfold a
    have ht : j.val/w < (e*layer m d)/2 := row j
    intro h
    rcases h with h|⟨_,h|h⟩|⟨_,h⟩
    · exact Nat.lt_irrefl d h
    · exact Nat.succ_ne_zero _ h
    · exact Nat.not_lt_of_ge ht h
    · exact Nat.succ_ne_zero _ h
  have hc (j) : kept G d extra (G.term d (c j)) := by
    unfold kept; rw [dc,ic]; unfold c b; omega
  let slot : Fin (grass b) → Entry L := fun j =>
    (⟨G.term d (a j),hr j⟩,⟨G.term d (c j),hc j⟩)
  apply free_rectangle L u hu _ slot _ (high G d extra)
  all_goals try
    intro x hx
    change ¬ kept G d extra x
    unfold kept; unfold high at hx; omega
  all_goals try
    intro r i
    have h : ¬ kept G d extra r.val := r.property
    change high G d extra (G.step i r.val)
    unfold high; rw [G.rise]; unfold kept at h
    have := G.nonpure i r.val
    omega
  all_goals try
    intro j
    change ¬ high G d extra (G.term d (a j))
    unfold high; rw [dr]; omega
  all_goals try
    intro j i
    change high G d extra (G.step i (G.term d (c j)))
    unfold high; rw [G.rise,dc]
    exact ⟨by omega,.inl (G.nonpure i _ (by rw [ic]; unfold c; omega))⟩
  intro j k h
  have h1 : G.term d (a j) = G.term d (a k) := congrArg (fun p : Entry L => p.1.val) h
  have h2 : G.term d (c j) = G.term d (c k) := congrArg (fun p : Entry L => p.2.val) h
  have h3 := congrArg G.idx h1
  have h4 := congrArg G.idx h2
  rw [ir,ir] at h3
  rw [ic,ic] at h4
  unfold a at h3; unfold c at h4
  have hd : j.val/w = k.val/w := by omega
  have hm : j.val%w = k.val%w := by omega
  have h5 := Nat.div_add_mod j.val w
  rw [hd,hm,Nat.div_add_mod] at h5
  exact Fin.ext h5.symm
end HilbertQuarter.Jets
