import Std

namespace HilbertQuarter.Band

abbrev Vec := List Nat

inductive LeVec : Vec → Vec → Prop
  | nil : LeVec [] []
  | cons {a b : Nat} {as bs : Vec} : a ≤ b → LeVec as bs → LeVec (a :: as) (b :: bs)

def downset (O : Vec → Prop) : Prop := ∀ ⦃a b⦄, O b → LeVec a b → O a

def orderConvex (S : Vec → Prop) : Prop :=
  ∀ ⦃a b c⦄, S a → S b → LeVec a c → LeVec c b → S c

def lower (a : Vec) : Vec := a.map (fun x => x / 2)


theorem lower_le (a : Vec) : LeVec (lower a) a := by
  induction a with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [lower, List.map_cons]
    exact .cons (by omega) ih


private theorem prod_step (a : Vec) :
    (a.map (fun x => x + 1)).prod ≤
      2 ^ a.length * (a.map (fun x => x / 2 + 1)).prod := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    have hx : x + 1 ≤ 2 * (x / 2 + 1) := by omega
    calc
      (x + 1) * (List.map (fun x => x + 1) xs).prod ≤
          (2 * (x / 2 + 1)) * (2 ^ xs.length * (List.map (fun x => x / 2 + 1) xs).prod) :=
        Nat.mul_le_mul hx ih
      _ = 2 ^ xs.length * 2 * ((x / 2 + 1) * (List.map (fun x => x / 2 + 1) xs).prod) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem product_bound_of_box_count (a : Vec) (h : Nat)
    (hbox : ((lower a).map (fun x => x + 1)).prod ≤ h) :
    (a.map (fun x => x + 1)).prod ≤ 2 ^ a.length * h := by
  have hbox' : (a.map (fun x => x / 2 + 1)).prod ≤ h := by
    simpa [lower, List.map_map, Function.comp_def] using hbox
  have h' := prod_step a
  exact Nat.le_trans h' (Nat.mul_le_mul_left _ hbox')

def box : Vec → List Vec
  | [] => [[]]
  | x::xs => (List.range (x+1)).flatMap fun i => (box xs).map (List.cons i)

theorem box_le {a b : Vec} (ha : a ∈ box b) : LeVec a b := by
  induction b generalizing a with
  | nil =>
    simp [box] at ha
    subst a
    exact .nil
  | cons x xs ih =>
    simp only [box,List.mem_flatMap,List.mem_range,List.mem_map] at ha
    obtain ⟨i,hi,u,hu,rfl⟩ := ha
    exact .cons (by omega) (ih hu)

theorem box_size (a : Vec) :
    (box a).length = (a.map (fun x => x+1)).prod := by
  induction a with
  | nil => simp [box]
  | cons x xs ih =>
    simp [box,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat]

theorem box_unique (a : Vec) : (box a).Nodup := by
  induction a with
  | nil => simp [box]
  | cons x xs ih =>
    simp only [box]
    generalize hk : List.range (x+1) = l
    have hl : l.Nodup := hk ▸ List.nodup_range
    clear hk
    induction l with
    | nil => simp
    | cons i l il =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_, il hl.2, ?_⟩
      · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
        exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) ih
      · intro u hu v hv he
        subst v
        simp only [List.mem_map,List.mem_flatMap] at hu hv
        obtain ⟨a,_,rfl⟩ := hu
        obtain ⟨j,hj,b,_,eq⟩ := hv
        exact hl.1 ((List.cons.inj eq).1 ▸ hj)

theorem size_le (a b : List Vec) (h : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    have hx : x ∈ b := sub (by simp)
    have hh : xs ⊆ b.erase x := by
      intro z hz
      have hz' : z ≠ x := by intro eq; subst z; exact h.1 hz
      exact (List.mem_erase_of_ne hz').mpr (sub (by simp [hz]))
    have hm := ih _ h.2 hh
    rw [List.length_erase_of_mem hx] at hm
    cases b <;> simp_all

theorem convex_diff {L U : Vec → Prop} (hl : downset L) (hu : downset U) :
    orderConvex (fun a => L a ∧ ¬ U a) := by
  intro a b c ha hb ac cb
  exact ⟨hl hb.1 cb,fun hc => ha.2 (hu hc ac)⟩

/-- L and U denote the standard sets of the lower and upper submodules.
    On the grid they agree with the unknown standard set O. -/
theorem band_bound (O : List Vec) (L U grid : Vec → Prop)
    (ho : downset (fun z => z ∈ O)) (hl : downset L) (hu : downset U)
    (left : ∀ z, grid z → L z → z ∈ O)
    (right : ∀ z, grid z → z ∈ O → U z)
    (a d u : Vec) (hd : grid d) (gu : grid u)
    (small : LeVec (lower a) d) (da : LeVec d a) (au : LeVec a u)
    (ha : L a ∧ ¬ U a) :
    d ∈ O ∧ u ∉ O ∧ (a.map (fun x => x+1)).prod ≤ 2^a.length * O.length := by
  have h := left d hd (hl ha.1 da)
  refine ⟨h,fun x => ha.2 (hu (right u gu x) au),product_bound_of_box_count a _ ?_⟩
  rw [← box_size]
  exact size_le _ _ (box_unique _) (fun _ hz => ho (ho h small) (box_le hz))
end HilbertQuarter.Band
