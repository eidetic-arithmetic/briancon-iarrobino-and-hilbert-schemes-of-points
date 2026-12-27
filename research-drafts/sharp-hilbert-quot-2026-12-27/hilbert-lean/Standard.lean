import Jets
namespace HilbertQuarter.Standard
open Jets Lower Dimension Chart
variable {T I K : Type} [Lean.Grind.Field K] {m e : Nat} (G : Grading T I m e)

structure Complete : Prop where
  size : ∀ x, G.idx x < e*layer m (G.deg x)
  back : ∀ x, G.term (G.deg x) (G.idx x) = x

def width (m e d : Nat) := e * layer m d

theorem positive_width (m d : Nat) (he : 0 < e) : 0 < width m e d :=
  Nat.mul_pos he (positive m d)

def block (d lo count : Nat) :=
  (List.range count).map fun i => G.term d (lo+i)

theorem mem_block (h : Complete G) (d lo count : Nat)
    (hs : lo+count ≤ width m e d) (x : T) :
    x ∈ block G d lo count ↔ G.deg x = d ∧ lo ≤ G.idx x ∧ G.idx x < lo+count := by
  simp only [block,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have t : lo+i < e*layer m d := by unfold width at hs; omega
    rw [G.degree _ _ t,G.index _ _ t]
    omega
  · rintro ⟨hd,hl,hu⟩
    refine ⟨G.idx x-lo,by omega,?_⟩
    rw [Nat.add_sub_of_le hl,← hd,h.back]

theorem unique_map {A : Type} (f : Nat → A) (n : Nat) (g : A → Nat)
    (hf : ∀ i, i < n → g (f i) = i) : ((List.range n).map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj lt eq
  simp only [List.length_range] at hi hj
  simp only [List.getElem_range] at eq
  have h := congrArg g eq
  rw [hf i hi,hf j hj] at h
  omega

theorem block_unique (d lo count : Nat) (hs : lo+count ≤ width m e d) :
    (block G d lo count).Nodup := by
  apply unique_map _ _ (fun x => G.idx x-lo)
  intro i hi
  have ht : lo+i < e*layer m d := by unfold width at hs; omega
  simp [G.index _ _ ht]

def below : Nat → List T
| 0 => []
| d+1 => below d ++ block G d 0 (width m e d)

theorem mem_below (h : Complete G) (d : Nat) (x : T) :
    x ∈ below G d ↔ G.deg x < d := by
  induction d with
  | zero => simp [below]
  | succ d ih =>
    rw [below,List.mem_append,ih,mem_block G h _ _ _ (by omega)]
    have a := h.size x
    unfold width
    by_cases hd : G.deg x = d
    · rw [hd] at a; omega
    omega

theorem below_unique (h : Complete G) (d : Nat) : (below G d).Nodup := by
  induction d with
  | zero => simp [below]
  | succ d ih =>
    rw [below,List.nodup_append]
    refine ⟨ih,block_unique G _ _ _ (by omega),?_⟩
    rintro x hx y hy rfl
    rw [mem_below G h] at hx
    rw [mem_block G h _ _ _ (by omega)] at hy
    omega

theorem len (d : Nat) : (below G d).length + width m e d = e*layer (m+1) d := by
  induction d with
  | zero => cases m <;> simp [below,width,layer]
  | succ d ih =>
    simp only [below,List.length_append,block,List.length_map,List.length_range]
    rw [ih,layer.eq_3 m d,Nat.mul_add]
    unfold width
    omega

def powers (d extra : Nat) := (List.range (extra+1)).map fun i => G.term (d+i) 0

theorem mem_powers (h : Complete G) (he : 0 < e) (d extra : Nat) (x : T) :
    x ∈ powers G d extra ↔ d ≤ G.deg x ∧ G.deg x ≤ d+extra ∧ G.idx x = 0 := by
  simp only [powers,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have a := positive_width m (d+i) he
    unfold width at a
    rw [G.degree _ _ a,G.index _ _ a]; omega
  · rintro ⟨hd,hx,hi⟩
    refine ⟨G.deg x-d,by omega,?_⟩
    rw [Nat.add_sub_of_le hd,← hi,h.back]

def terms (d extra : Nat) := below G d ++
  (block G d (width m e d/2+1) (width m e d-1-width m e d/2) ++ powers G d extra)

theorem standard (h : Complete G) (he : 0 < e) (d extra : Nat) :
    (terms G d extra).Nodup ∧
    (∀ x, x ∈ terms G d extra ↔ kept G d extra x) ∧
    (terms G d extra).length = midpoint m e (d+1) + extra := by
  have hp := positive_width m d he
  have eq : width m e d/2+1+(width m e d-1-width m e d/2) = width m e d := by omega
  have hb := mem_block G h d _ _ (Nat.le_of_eq eq)
  refine ⟨?_,?_,?_⟩
  · rw [terms,List.nodup_append,List.nodup_append]
    refine ⟨below_unique G h _,⟨block_unique G _ _ _ (Nat.le_of_eq eq),?_,?_⟩,?_⟩
    · apply unique_map _ _ (fun x => G.deg x-d)
      intro i _
      have a := positive_width m (d+i) he
      unfold width at a
      simp [G.degree _ _ a]
    · rintro x hx y hy rfl
      rw [hb] at hx
      rw [mem_powers G h he] at hy
      omega
    · rintro x hx y hy rfl
      rw [mem_below G h] at hx
      rw [List.mem_append,hb,mem_powers G h he] at hy
      omega
  · intro x
    rw [terms,List.mem_append,List.mem_append,mem_below G h,hb,mem_powers G h he,eq]
    have a := h.size x
    unfold kept width
    by_cases hd : G.deg x = d
    · rw [hd] at a; omega
    omega
  · simp only [terms,List.length_append,block,powers,List.length_map,List.length_range,
      midpoint,Nat.add_sub_cancel]
    have l := len G d
    unfold width at *
    omega

theorem lower_chart (h : Complete G) (he : 0 < e) (d n : Nat)
    (hn : midpoint m e (d+1) ≤ n) (u : Nat → K) (hu : Function.Injective u) :
    ∃ L : Layout T I, L.step = G.step ∧ L.basis.length = n ∧
      (L.basis.map Subtype.val).Nodup ∧ (∀ x, x ∈ L.basis) ∧
      chain (basic (bounded (K := K) L (high G d (n-midpoint m e (d+1))))) (grass (e*layer m d)) := by
  let extra := n-midpoint m e (d+1)
  obtain ⟨ha,hb,hc⟩ := standard G h he d extra
  let b := (terms G d extra).attachWith (kept G d extra) (fun x hx => (hb x).mp hx)
  refine ⟨⟨G.step,kept G d extra,b⟩,rfl,?_,?_,?_,half_chart G u hu d extra b⟩
  · change b.length = n
    rw [show b.length = (terms G d extra).length from List.length_attachWith,hc]
    unfold extra; omega
  · change (b.map Subtype.val).Nodup
    simpa [b] using ha
  · intro x
    exact (List.mem_attachWith _ _).mpr ((hb _).mpr x.property)
end HilbertQuarter.Standard
