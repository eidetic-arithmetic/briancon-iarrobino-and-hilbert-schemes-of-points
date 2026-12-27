import PolynomialMap
namespace HilbertQuarter.MatrixChart
open Dimension Monomial Jets Relations Chart PolynomialMap Transfer
variable {m e : Nat} {K : Type} [Lean.Grind.Field K]
def origin : (m : Nat) → Mon m
| 0 => .last 0
| m+1 => .cons 0 (origin m)
def run {m} (w : List (Var m)) := w.foldr step (origin m)

theorem lift_run (w : List (Var m)) :
    run (w.map Var.rest) = Mon.cons 0 (run w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change step (.rest i) (run (w.map Var.rest)) = Mon.cons 0 (step i (run w))
    rw [ih]; rfl

theorem reached (x : Mon m) : ∃ w, run w = x := by
  induction x with
  | last n =>
    induction n with
    | zero => exact ⟨[],rfl⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      exact ⟨.last :: w,by change step .last (run w) = _; rw [hw]; rfl⟩
  | cons a x ih =>
    obtain ⟨w,hw⟩ := ih
    induction a with
    | zero => exact ⟨w.map Var.rest,by rw [lift_run,hw]⟩
    | succ a ha =>
      obtain ⟨v,hv⟩ := ha
      exact ⟨.first :: v,by change step .first (run v) = _; rw [hv]; rfl⟩

noncomputable def word (x : Mon m) := Classical.choose (reached x)
abbrev Frame (m e : Nat) := Layout (Term m e) (Var m)
variable (L : Frame m e)
abbrev Cell := (Fin e ⊕ (Var m × Col L)) × Col L

noncomputable def coordinate (t : Term m e) (c : Col L) : Form K (Entry L) := by
  classical
  exact if h : L.std t then .c (if t = c.val then 1 else 0) else .x (⟨t,h⟩,c)

theorem coord_eval (t : Term m e) (c : Col L) (f : Entry L → K) :
    (coordinate L t c).atPt f = nf L f t c := by
  unfold coordinate nf
  split <;> simp [Form.atPt]

noncomputable def pack : Cell L → Form K (Entry L)
| (.inl j,c) => coordinate L (origin m,j) c
| (.inr (i,s),c) => coordinate L (L.step i s.val) c
def addList {A : Type} : List (Form K A) → Form K A
| [] => .c 0
| p::l => .add p (addList l)
theorem eval_list {A B : Type} (l : List B) (p : B → Form K A) (x : A → K) :
    (addList (l.map p)).atPt x = sum (l.map fun s => (p s).atPt x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,addList,Form.atPt,sum,ih]

def vec (j : Fin e) : List (Var m) → Col L → Form K (Cell L)
| [],c => .x (.inl j,c)
| i::w,c => addList (L.basis.map fun s => .mul (vec j w s) (.x (.inr (i,s),c)))

def ordinary := L.step = fun i x => (step i x.1,x.2)

theorem vec_eval (hs : ordinary L) (un : L.basis.Nodup) (all : ∀ x, x ∈ L.basis)
    (f : Entry L → K) (hf : compatible L f) (j : Fin e) (w : List (Var m)) (c : Col L) :
    (vec L j w c).atPt (applyMap (pack L) f) = nf L f (run w,j) c := by
  induction w generalizing c with
  | nil => exact coord_eval L _ _ _
  | cons i w ih =>
    have eq : (run (i::w),j) = L.step i (run w,j) := by unfold ordinary at hs; rw [hs]; rfl
    rw [eq,step_eq L f hf un all,vec,eval_list]
    congr 2
    funext s
    rw [Form.atPt,ih]
    exact congrArg (fun z => nf L f (run w,j) s * z) (coord_eval L _ _ _)

noncomputable def evalTerm (t : Term m e) (c : Col L) : Form K (Cell L) :=
  vec L t.2 (word t.1) c

theorem recovers (hs : ordinary L) (un : L.basis.Nodup) (all : ∀ x, x ∈ L.basis)
    (f : Entry L → K) (hf : compatible L f) (t : Term m e) (c : Col L) :
    (evalTerm L t c).atPt (applyMap (pack L) f) = nf L f t c := by
  unfold evalTerm word
  rw [vec_eval L hs un all f hf,Classical.choose_spec (reached t.1)]

def matrix (x : Cell L → K) (i : Var m) (a c : Col L) := x (.inr (i,a),c)
def mulRow (x : Cell L → K) (i : Var m) (v : Col L → K) (c : Col L) :=
  sum (L.basis.map fun b => v b * matrix L x i b c)
noncomputable def delta (a c : Col L) : K := by classical exact if a = c then 1 else 0

def equations (p : Bool) (x : Cell L → K) :=
  (∀ i j a c, mulRow L x j (matrix L x i a) c = mulRow L x i (matrix L x j a) c) ∧
  (∀ a c : Col L, (evalTerm L a.val c).atPt x = delta L a c) ∧
  (p = true → ∃ cap, ∀ t : Term m e, cap < deg t.1 → ∀ c, (evalTerm L t c).atPt x = 0)

theorem packed (hs : ordinary L) (un : L.basis.Nodup) (all : ∀ x, x ∈ L.basis)
    (p : Bool) (f : Entry L → K) (hf : locus L p f) :
    equations L p (applyMap (pack L) f) := by
  have mat (i : Var m) (a c : Col L) :
      matrix L (applyMap (pack L) f) i a c = nf L f (L.step i a.val) c :=
    coord_eval L _ _ _
  have mul (i j : Var m) (a c : Col L) :
      mulRow L (applyMap (pack L) f) j (matrix L (applyMap (pack L) f) i a) c =
        nf L f (L.step j (L.step i a.val)) c := by
    rw [step_eq L f hf.1 un all]
    simp only [mulRow,mat]
  refine ⟨?_,?_,?_⟩
  · intro i j a c
    rw [mul,mul]
    unfold ordinary at hs
    simp only [hs]
    rw [commute]
  · intro a c
    rw [recovers L hs un all f hf.1]
    unfold nf delta
    rw [dite_eq_left a.property]
    split <;> split <;> grind
  · intro h
    obtain ⟨cap,hc⟩ := hf.2 h
    refine ⟨cap,fun t ht c => ?_⟩
    rw [recovers L hs un all f hf.1]
    exact hc _ ht c

noncomputable def unpack (r : Entry L) : Form K (Cell L) := evalTerm L r.1.val r.2
theorem inverse (hs : ordinary L) (un : L.basis.Nodup) (all : ∀ x, x ∈ L.basis)
    (p : Bool) (f : Entry L → K) (hf : locus L p f) :
    applyMap (unpack L) (applyMap (pack L) f) = f := by
  funext r
  change (evalTerm L r.1.val r.2).atPt (applyMap (pack L) f) = _
  rw [recovers L hs un all f hf.1]
  unfold nf
  rw [dite_eq_right r.1.property]

def hasChain (K : Type) [Lean.Grind.Field K] (m e n d : Nat) (p : Bool) :=
  ∃ L : Frame m e, ordinary L ∧ L.basis.length = n ∧ L.basis.Nodup ∧
    (∀ x, x ∈ L.basis) ∧ chain (basic (equations (K := K) L p)) d

theorem move {n d p} (h : chartChain K m e n d p) : hasChain K m e n d p := by
  obtain ⟨F,hs,hl,un,all,hc⟩ := h
  exact ⟨F,hs,hl,un,all,transport _ _ (packed F hs un all p) (inverse F hs un all p) hc⟩

open Lower
theorem uniform_lower (u : Nat → K) (hu : Function.Injective u)
    (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    ∃ C, ∀ e n, 0 < e → C*e ≤ n →
      ∃ d, hasChain K m e n d true ∧ hasChain K m e n d false ∧
      e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1)*(k+1)^(2*m*(m+1)) := by
  obtain ⟨C,h⟩ := uniform_both u hu m hm k
  refine ⟨C,?_⟩
  intro e n he hn
  obtain ⟨d,a,b,z⟩ := h e n he hn
  exact ⟨d,move a,move b,z⟩
end HilbertQuarter.MatrixChart
