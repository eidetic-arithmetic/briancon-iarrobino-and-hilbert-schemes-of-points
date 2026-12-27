import Monomial

/-! Exact free positions in a truncated module. The coefficient model uses
all formal series. The sole ideal condition needed for the pivot count is
closure under multiplying a relation by a monomial. -/
namespace HilbertQuarter.Rigidity
open Monomial Standard Lower
variable {m e : Nat}

def mul : {m : Nat} → Mon m → Mon m → Mon m
  | _, .last a, .last b => .last (a+b)
  | _, .cons a x, .cons b y => .cons (a+b) (mul x y)

theorem degree_mul (x y : Mon m) : deg (mul x y) = deg x + deg y := by
  induction x with
  | last => cases y; rfl
  | cons a x ih => cases y; simp only [mul,deg,ih]; omega

theorem cancel (x y z : Mon m) (h : mul x y = mul x z) : y = z := by
  induction x with
  | last => cases y; cases z; simp [mul] at h; rw [h]
  | cons a x ih =>
    cases y; cases z
    simp only [mul,Mon.cons.injEq,Nat.add_left_cancel_iff] at h
    rw [h.1,ih _ _ h.2]

theorem comm (x y : Mon m) : mul x y = mul y x := by
  induction x with
  | last => cases y; simp [mul,Nat.add_comm]
  | cons a x ih => cases y; simp [mul,ih,Nat.add_comm]

def lex : {m : Nat} → Mon m → Mon m → Prop
  | _, .last a, .last b => a ≤ b
  | _, .cons a x, .cons b y => a < b ∨ (a = b ∧ lex x y)

theorem lex_total (x y : Mon m) : lex x y ∨ lex y x := by
  induction x with
  | last => cases y; simp only [lex]; omega
  | cons a x ih =>
    cases y with
    | cons b y => simp only [lex]; have := ih y; grind

theorem lex_trans {x y z : Mon m} (h : lex x y) (k : lex y z) : lex x z := by
  induction x with
  | last => cases y; cases z; simp only [lex] at *; omega
  | cons a x ih =>
    cases y with
    | cons b y =>
      cases z with
      | cons c z =>
        simp only [lex] at h k ⊢
        rcases h with h|⟨h,l⟩
        · left; omega
        rcases k with k|⟨k,r⟩
        · left; omega
        exact .inr ⟨h.trans k,ih l r⟩

theorem lex_mul (a x y : Mon m) (h : lex x y) : lex (mul a x) (mul a y) := by
  induction a with
  | last => cases x; cases y; simp only [mul,lex] at *; omega
  | cons n a ih =>
    cases x; cases y
    simp only [mul,lex] at h ⊢
    rcases h with h|⟨h,l⟩
    · left; omega
    exact .inr ⟨by omega,ih _ _ l⟩

def prior (x y : Term m e) :=
  deg x.1 < deg y.1 ∨ (deg x.1 = deg y.1 ∧
    (x.2.val < y.2.val ∨ (x.2.val = y.2.val ∧ lex x.1 y.1)))

theorem prior_total (x y : Term m e) : prior x y ∨ prior y x := by
  have := lex_total x.1 y.1
  unfold prior; grind

theorem prior_trans {x y z : Term m e} (h : prior x y) (k : prior y z) :
    prior x z := by
  unfold prior at *
  by_cases a : lex x.1 y.1
  · by_cases b : lex y.1 z.1
    · have := lex_trans a b; grind
    grind
  grind

def shift (a : Mon m) (x : Term m e) : Term m e := (mul a x.1,x.2)

theorem prior_shift {x y : Term m e} (a : Mon m) (h : prior x y) :
    prior (shift a x) (shift a y) := by
  simp only [prior,shift,degree_mul] at h ⊢
  by_cases hl : lex x.1 y.1
  · have := lex_mul a _ _ hl; grind
  grind

theorem minimum (l : List (Term m e)) (P : Term m e → Prop)
    (hne : ∃ x ∈ l, P x) :
    ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → prior x y := by
  induction l with
  | nil => simp at hne
  | cons x xs ih =>
    by_cases h : ∃ y ∈ xs, P y
    · obtain ⟨y,hy,py,le⟩ := ih h
      by_cases a : P x ∧ prior x y
      · refine ⟨x,by simp,a.1,?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact (prior_total _ _).elim id id
        exact prior_trans a.2 (le z hz pz)
      refine ⟨y,by simp [hy],py,?_⟩
      intro z hz pz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (prior_total _ _).resolve_left (fun h' => a ⟨pz,h'⟩)
      exact le z hz pz
    · obtain ⟨z,hz,pz⟩ := hne
      rcases List.mem_cons.mp hz with rfl|hz
      · refine ⟨z,by simp,pz,?_⟩
        intro v hv pv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact (prior_total _ _).elim id id
        exact False.elim (h ⟨v,hv,pv⟩)
      exact False.elim (h ⟨z,hz,pz⟩)

variable {K : Type} [Lean.Grind.Field K]
abbrev Series (K : Type) (m e : Nat) := Term m e → K

/-- A relation is specified by its formal coefficients. The hypothesis is
the coefficientwise rule for multiplication by an arbitrary monomial. -/
def Stable (R : Series K m e → Prop) :=
  ∀ f, R f → ∀ a : Mon m, ∃ g, R g ∧
    (∀ x, g (shift a x) = f x) ∧
    (∀ y, g y ≠ 0 → ∃ x, shift a x = y)

def pivot (R : Series K m e → Prop) (x : Term m e) :=
  ∃ f, R f ∧ f x ≠ 0 ∧ ∀ y, f y ≠ 0 → prior x y

theorem pivot_mul {R : Series K m e → Prop} (stable : Stable R) (x : Term m e)
    (h : pivot R x) (a : Mon m) : pivot R (shift a x) := by
  obtain ⟨f,hf,hx,least⟩ := h
  obtain ⟨g,hg,eq,back⟩ := stable f hf a
  refine ⟨g,hg,by rwa [eq],?_⟩
  intro y hy
  obtain ⟨w,rfl⟩ := back y hy
  rw [eq] at hy
  exact prior_shift a (least w hy)

def bad (R : Series K m e → Prop) (s : Nat) (i : Fin e) :=
  ∃ a : Mon m, deg a < s ∧ pivot R (a,i)

/-- Congruence modulo the relations and all terms of degree at least s. -/
def congruent (R : Series K m e → Prop) (s : Nat) (f g : Series K m e) :=
  ∃ h, R h ∧ ∀ x, deg x.1 < s → h x = f x - g x

def supported (s : Nat) (L : List (Fin e)) (f : Series K m e) :=
  ∀ x, f x ≠ 0 → deg x.1 < s ∧ x.2 ∈ L

/-- The map from all coefficient arrays on good positions at depth s
to congruence classes is injective. This uses lowest degree first. -/
theorem free {R : Series K m e → Prop} {s : Nat} {L : List (Fin e)}
    (good : ∀ i ∈ L, ¬ bad R s i)
    {f g : Series K m e} (hf : supported s L f) (hg : supported s L g)
    (h : congruent R s f g) : f = g := by
  obtain ⟨r,hr,eq⟩ := h
  funext x
  by_cases ht : f x = g x
  · exact ht
  have hx : deg x.1 < s := by
    by_cases hz : f x = 0
    · exact (hg x (by intro hh; exact ht (hz.trans hh.symm))).1
    exact (hf x hz).1
  have he : 0 < e := Nat.lt_of_le_of_lt (Nat.zero_le x.2.val) x.2.isLt
  let G := grading m e he
  have mem (z : Term m e) : z ∈ below G s ↔ deg z.1 < s :=
    mem_below G (complete m e he) s z
  have nz : r x ≠ 0 := by rw [eq x hx]; grind
  obtain ⟨y,hy,ny,least⟩ := minimum (below G s) (fun z => r z ≠ 0) ⟨x,(mem x).mpr hx,nz⟩
  have dy := (mem y).mp hy
  have py : pivot R y := by
    refine ⟨r,hr,ny,?_⟩
    intro z hz
    by_cases hlow : deg z.1 < s
    · exact least z ((mem z).mpr hlow) hz
    exact .inl (by omega)
  have pos : y.2 ∈ L := by
    by_cases hfy : f y = 0
    · have ng : g y ≠ 0 := by rw [eq y dy] at ny; grind
      exact (hg y ng).2
    exact (hf y hfy).2
  exact False.elim (good y.2 pos ⟨y.1,dy,py⟩)

theorem list_le {A : Type} (a b : List A) (h : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  classical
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

def jet (m t : Nat) := below (grading m 1 (by decide)) t

theorem jet_size (m d : Nat) : (jet m (d+1)).length = layer (m+1) d := by
  have h := len (grading m 1 (by decide)) d
  simp only [jet,below,List.length_append,block,List.length_map,List.length_range]
  simpa using h

theorem extract {R : Series K m e → Prop} (stable : Stable R)
    (s t : Nat) (hs : s ≤ t) (B : List (Fin e)) (hB : B.Nodup)
    (hb : ∀ i ∈ B, bad R s i) :
    ∃ C : List (Term m e), C.Nodup ∧ C.length = B.length * layer (m+1) (t-s) ∧
      ∀ x ∈ C, x.2 ∈ B ∧ deg x.1 < t ∧ pivot R x := by
  induction B with
  | nil => exact ⟨[],by simp⟩
  | cons i B ih =>
    rw [List.nodup_cons] at hB
    obtain ⟨C,uc,lc,hc⟩ := ih hB.2 (fun j hj => hb j (by simp [hj]))
    obtain ⟨a,ha,pa⟩ := hb i (by simp)
    let X := jet m (t-s+1)
    let F := fun x : Term m 1 => shift x.1 (a,i)
    have inj : Function.Injective F := by
      intro x y he
      have hx : mul x.1 a = mul y.1 a := congrArg Prod.fst he
      rw [comm x.1,comm y.1] at hx
      exact Prod.ext (cancel a _ _ hx) (Subsingleton.elim _ _)
    have uniq : (X.map F).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (inj eq))
        (below_unique _ (complete m 1 (by decide)) _)
    refine ⟨X.map F ++ C,?_,?_,?_⟩
    · rw [List.nodup_append]
      refine ⟨uniq,uc,?_⟩
      intro x hx y hy he
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      subst y
      exact hB.1 (hc _ hy).1
    · rw [List.length_append,List.length_map,lc,List.length_cons,Nat.succ_mul]
      unfold X
      rw [jet_size,Nat.add_comm]
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
        have dz : deg z.1 < t-s+1 :=
          (mem_below _ (complete m 1 (by decide)) _ _).mp hz
        refine ⟨List.mem_cons_self,?_,pivot_mul stable _ pa _⟩
        change deg (mul z.1 a) < t
        rw [degree_mul]; omega
      obtain ⟨hi,d,p⟩ := hc x h
      exact ⟨by simp [hi],d,p⟩

noncomputable section
open Classical

def terms (m e t : Nat) (he : 0 < e) := below (grading m e he) t

def pivots (R : Series K m e → Prop) (t : Nat) (he : 0 < e) :=
  (terms m e t he).filter (fun x => decide (pivot R x))

def standards (R : Series K m e → Prop) (t : Nat) (he : 0 < e) :=
  (terms m e t he).filter (fun x => !decide (pivot R x))

def defect (R : Series K m e → Prop) (t : Nat) (he : 0 < e) :=
  e * (jet m t).length - (standards R t he).length

theorem terms_count (m e t : Nat) (he : 0 < e) :
    (terms m e t he).length = e * (jet m t).length := by
  cases t with
  | zero => simp [terms,jet,below]
  | succ d =>
    rw [jet_size]
    simp only [terms,below,List.length_append,block,List.length_map,List.length_range]
    exact len _ _

theorem mem_pivots (R : Series K m e → Prop) (t : Nat) (he : 0 < e) (x : Term m e) :
    x ∈ pivots R t he ↔ deg x.1 < t ∧ pivot R x := by
  simp only [pivots,terms,List.mem_filter,mem_below _ (complete m e he),decide_eq_true_eq]
  rfl

theorem mem_standards (R : Series K m e → Prop) (t : Nat) (he : 0 < e) (x : Term m e) :
    x ∈ standards R t he ↔ deg x.1 < t ∧ ¬pivot R x := by
  have hm : x ∈ terms m e t he ↔ deg x.1 < t := mem_below _ (complete m e he) _ _
  simp [standards,hm]

theorem count_split (R : Series K m e → Prop) (t : Nat) (he : 0 < e) :
    (pivots R t he).length + (standards R t he).length = e * (jet m t).length := by
  have h := (List.filter_append_perm (fun x => decide (pivot R x)) (terms m e t he)).length_eq
  rw [List.length_append,terms_count] at h
  exact h

theorem count_defect (R : Series K m e → Prop) (t : Nat) (he : 0 < e) :
    (pivots R t he).length = defect R t he := by
  unfold defect
  have := count_split R t he
  omega

/-- Exact finite rigidity. The number of positions lost at depth s is
at most floor(Δ_t/N_{t-s+1}), where Δ_t is the defect of the standard
staircase. On all other positions the full truncated free coefficient
arrays inject modulo the relation space and terms of degree ≥ s. -/
theorem intrinsic {R : Series K m e → Prop} (stable : Stable R) (he : 0 < e)
    (s t : Nat) (hs : s ≤ t) :
    ∃ L : List (Fin e), L.Nodup ∧
      e - defect R t he / layer (m+1) (t-s) ≤ L.length ∧
      (e - L.length) * layer (m+1) (t-s) ≤ defect R t he ∧
      (∀ i ∈ L, ¬ bad R s i) ∧
      (∀ f g : Series K m e, supported s L f → supported s L g →
        congruent R s f g → f = g) := by
  let p := fun i => decide (bad R s i)
  let B := (List.finRange e).filter p
  let L := (List.finRange e).filter (fun i => ! p i)
  have ub : B.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange e)
  have ul : L.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange e)
  have hl : B.length + L.length = e := by
    have h := (List.filter_append_perm p (List.finRange e)).length_eq
    rwa [List.length_append,List.length_finRange] at h
  have hb : ∀ i ∈ B, bad R s i := by simp [B,p]
  have hg : ∀ i ∈ L, ¬ bad R s i := by simp [L,p]
  obtain ⟨C,uc,lc,hc⟩ := extract stable s t hs B ub hb
  have hh : B.length * layer (m+1) (t-s) ≤ defect R t he := by
    rw [←lc,←count_defect]
    exact list_le C _ uc (fun x hx => (mem_pivots R t he x).mpr (hc x hx).2)
  have hdiv := (Nat.le_div_iff_mul_le (positive (m+1) (t-s))).mpr hh
  exact ⟨L,ul,by omega,by rwa [show e-L.length = B.length by omega],
    hg,fun _ _ hf hfg eq => free hg hf hfg eq⟩

/-- A defect smaller than one position's packet forces containment of the
entire relation space in the s-th power of the maximal ideal. -/
theorem containment {R : Series K m e → Prop} (stable : Stable R) (he : 0 < e)
    (s t : Nat) (hs : s ≤ t) (small : defect R t he < layer (m+1) (t-s)) :
    ∀ f, R f → ∀ x, deg x.1 < s → f x = 0 := by
  intro f hf x hx
  by_cases z : f x = 0
  · exact z
  let G := grading m e he
  have mem (y : Term m e) : y ∈ below G s ↔ deg y.1 < s :=
    mem_below G (complete m e he) s y
  obtain ⟨y,hy,ny,least⟩ := minimum (below G s) (fun w => f w ≠ 0)
    ⟨x,(mem x).mpr hx,z⟩
  have dy := (mem y).mp hy
  have py : pivot R y := by
    refine ⟨f,hf,ny,?_⟩
    intro w hw
    by_cases hlow : deg w.1 < s
    · exact least w ((mem w).mpr hlow) hw
    exact .inl (by omega)
  obtain ⟨C,uc,lc,hc⟩ := extract stable s t hs [y.2] (by simp) (by
    intro i hi
    simp at hi
    subst i
    exact ⟨y.1,dy,py⟩)
  have b := list_le C (pivots R t he) uc (fun w hw => (mem_pivots R t he w).mpr (hc w hw).2)
  rw [lc,count_defect] at b
  simp only [List.length_cons,List.length_nil] at b
  omega
end

theorem lex_antisymm {a b : Mon m} (h : lex a b) (k : lex b a) : a = b := by
  induction a with
  | last => cases b; simp only [lex] at h k; congr 1; omega
  | cons n x ih =>
    cases b with
    | cons p y =>
      simp only [lex] at h k
      have e : n = p := by omega
      subst p
      exact congrArg (Mon.cons n) (ih (h.resolve_left (Nat.lt_irrefl n)).2
        (k.resolve_left (Nat.lt_irrefl n)).2)

theorem prior_antisymm {x y : Term m e} (h : prior x y) (k : prior y x) : x = y := by
  unfold prior at h k
  have hd : deg x.1 = deg y.1 := by omega
  have hi : x.2.val = y.2.val := by omega
  have hx := ((h.resolve_left (by omega)).2.resolve_left (by omega)).2
  have hy := ((k.resolve_left (by omega)).2.resolve_left (by omega)).2
  exact Prod.ext (lex_antisymm hx hy) (Fin.ext hi)

structure Linear (R : Series K m e → Prop) : Prop where
  zero : R (fun _ => 0)
  add : ∀ f g, R f → R g → R (fun x => f x + g x)
  scale : ∀ c f, R f → R (fun x => c*f x)

noncomputable section
open Classical

/-- Clear a finite set of pivots in order. Outside the list, all terms
preceding every listed pivot retain their coefficients. -/
theorem eliminate {R : Series K m e → Prop} (lin : Linear R)
    (xs : List (Term m e)) (un : xs.Nodup) (all : ∀ x ∈ xs, pivot R x)
    (f : Series K m e) :
    ∃ r, R r ∧ (∀ x ∈ xs, r x = f x) ∧
      (∀ z, (∀ x ∈ xs, ¬ prior x z) → r z = 0) := by
  by_cases hn : xs = []
  · exact ⟨_,lin.zero,by simp [hn]⟩
  have ex : ∃ x ∈ xs, True := by
    cases xs with
    | nil => contradiction
    | cons a _ => exact ⟨a,by simp⟩
  obtain ⟨x,hx,_,le⟩ := minimum xs (fun _ => True) ex
  obtain ⟨p,hp,nz,lead⟩ := all x hx
  let c := f x / p x
  obtain ⟨r,hr,agree,na⟩ := eliminate lin (xs.erase x) (un.erase x)
    (fun y hy => all y (List.mem_of_mem_erase hy)) (fun z => f z - c*p z)
  have rz : r x = 0 := by
    apply na
    intro y hy py
    have he := prior_antisymm py (le y (List.mem_of_mem_erase hy) trivial)
    subst y
    exact un.not_mem_erase hy
  refine ⟨_,lin.add _ _ hr (lin.scale c p hp),?_,?_⟩
  · intro z hz
    by_cases he : z = x
    · subst z; unfold c; grind
    have h := agree z ((List.mem_erase_of_ne he).mpr hz)
    grind
  · intro z hz
    have a := na z (fun y hy => hz y (List.mem_of_mem_erase hy))
    have b : p z = 0 := by
      by_cases he : p z = 0
      · exact he
      exact False.elim (hz x hx (lead z he))
    rw [a,b]
    grind
termination_by xs.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  have := List.length_pos_of_mem hx
  omega

def normal (R : Series K m e → Prop) (t : Nat) (g : Series K m e) :=
  ∀ x, g x ≠ 0 → deg x.1 < t ∧ ¬ pivot R x

theorem normal_exists {R : Series K m e → Prop} (lin : Linear R) (he : 0 < e)
    (t : Nat) (f : Series K m e) :
    ∃ g, normal R t g ∧ congruent R t f g := by
  have un : (pivots R t he).Nodup :=
    List.Nodup.sublist List.filter_sublist (below_unique _ (complete m e he) _)
  obtain ⟨r,hr,eq,_⟩ := eliminate lin (pivots R t he) un
    (fun x hx => ((mem_pivots R t he x).mp hx).2) f
  let g := fun x : Term m e => if deg x.1 < t then f x - r x else 0
  refine ⟨g,?_,r,hr,?_⟩
  · intro x hx
    unfold g at hx
    split at hx
    next h =>
      refine ⟨h,fun px => ?_⟩
      have hz := eq x ((mem_pivots R t he x).mpr ⟨h,px⟩)
      grind
    next => contradiction
  · intro x hx
    unfold g; rw [ite_eq_left hx]; grind

theorem normal_unique {R : Series K m e → Prop} (he : 0 < e) (t : Nat)
    {f g : Series K m e} (hf : normal R t f) (hg : normal R t g)
    (h : congruent R t f g) : f = g := by
  obtain ⟨r,hr,eq⟩ := h
  funext x
  by_cases ht : f x = g x
  · exact ht
  have hx : deg x.1 < t := by
    by_cases hz : f x = 0
    · exact (hg x (by intro hh; exact ht (hz.trans hh.symm))).1
    exact (hf x hz).1
  let G := grading m e he
  have mem (y : Term m e) : y ∈ below G t ↔ deg y.1 < t :=
    mem_below G (complete m e he) t y
  have nz : r x ≠ 0 := by rw [eq x hx]; grind
  obtain ⟨y,hy,ny,least⟩ := minimum (below G t) (fun z => r z ≠ 0) ⟨x,(mem x).mpr hx,nz⟩
  have dy := (mem y).mp hy
  have py : pivot R y := by
    refine ⟨r,hr,ny,?_⟩
    intro z hz
    by_cases hlow : deg z.1 < t
    · exact least z ((mem z).mpr hlow) hz
    exact .inl (by omega)
  by_cases hfy : f y = 0
  · have ng : g y ≠ 0 := by rw [eq y dy] at ny; grind
    exact False.elim ((hg y ng).2 py)
  exact False.elim ((hf y hfy).2 py)
end

/-- Each truncated congruence class has a unique array supported on
the enumerated standard coordinates. -/
theorem canonical {R : Series K m e → Prop} (lin : Linear R) (he : 0 < e)
    (t : Nat) (f : Series K m e) :
    ∃ g, (∀ x, g x ≠ 0 → x ∈ standards R t he) ∧ congruent R t f g ∧
      ∀ g', (∀ x, g' x ≠ 0 → x ∈ standards R t he) → congruent R t f g' → g = g' := by
  obtain ⟨g,hg,hr⟩ := normal_exists lin he t f
  refine ⟨g,fun x hx => (mem_standards R t he x).mpr (hg x hx),hr,?_⟩
  intro g' hg' hr'
  apply normal_unique he t hg (fun x hx => (mem_standards R t he x).mp (hg' x hx))
  obtain ⟨r,h,eq⟩ := hr
  obtain ⟨q,k,eq'⟩ := hr'
  refine ⟨_,lin.add _ _ k (lin.scale (-1) _ h),?_⟩
  intro x hx
  rw [eq x hx,eq' x hx]
  grind

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n h => exact Nat.mul_pos (Nat.succ_pos n) h

theorem volume_ratio (m t q : Nat) (ht : m+1 ≤ t) (hq : 0 < q) :
    (jet m t).length ≤ (2*q)^(m+1) * layer (m+1) (t/q) := by
  have a := Nat.div_add_mod t q
  have b := Nat.mod_lt t hq
  have h : t+(m+1) ≤ 2*q*(t/q+1) := by
    rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
    omega
  have h1 := (bounds t (m+1)).2
  have h2 := Nat.pow_le_pow_left h (m+1)
  have h3 := Nat.mul_le_mul_left ((2*q)^(m+1)) (bounds (t/q+1) (m+1)).1
  rw [Nat.mul_pow] at h2
  apply Nat.le_of_mul_le_mul_left _ (fac_pos (m+1))
  rw [Nat.mul_left_comm (fac (m+1)),count]
  have eq : (jet m t).length = layer (m+1) (t-1) := by
    have h' := jet_size m (t-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h'
    exact h'
  rw [eq,count,Nat.sub_add_cancel (by omega : 1 ≤ t)]
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Quantitative near-saturation for any integer accuracy q. Relative
defect ≤ 1/(q*(2q)^r) suffices to lose at most 1/q of the depth and
at most 1/q of the positions simultaneously, uniformly in the rank. -/
theorem uniform_free {R : Series K m e → Prop} (stable : Stable R) (he : 0 < e)
    (t q : Nat) (ht : m+1 ≤ t) (hq : 0 < q)
    (small : q*(2*q)^(m+1) * defect R t he ≤ e*(jet m t).length) :
    ∃ s, s ≤ t ∧ q*(t-s) ≤ t ∧ ∃ L : List (Fin e), L.Nodup ∧
      q*(e-L.length) ≤ e ∧
      (∀ f g : Series K m e, supported s L f → supported s L g →
        congruent R s f g → f = g) ∧
      (e < q → ∀ f, R f → ∀ x, deg x.1 < s → f x = 0) := by
  let s := t-t/q
  have eq : t-s = t/q := Nat.sub_sub_self (Nat.div_le_self t q)
  have hs : s ≤ t := Nat.sub_le _ _
  obtain ⟨L,un,_,loss,_,inj⟩ := intrinsic stable he s t hs
  have scaled : q * defect R t he ≤ e * layer (m+1) (t-s) := by
    have h := Nat.le_trans small (Nat.mul_le_mul_left e (volume_ratio m t q ht hq))
    rw [eq]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := m+1) (show 0 < 2*q by omega))
    rw [Nat.mul_left_comm ( (2*q)^(m+1) ) q, ← Nat.mul_assoc q,
      Nat.mul_left_comm ((2*q)^(m+1)) e]
    exact h
  have count' := Nat.le_trans (Nat.mul_le_mul_left q loss) scaled
  rw [← Nat.mul_assoc] at count'
  refine ⟨s,hs,by rw [eq]; exact Nat.mul_div_le _ _,L,un,
    Nat.le_of_mul_le_mul_right count' (positive _ _),inj,?_⟩
  intro heq
  apply containment stable he s t hs
  have hh := Nat.mul_lt_mul_of_pos_right heq (positive (m+1) (t-s))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt scaled hh)
end HilbertQuarter.Rigidity
