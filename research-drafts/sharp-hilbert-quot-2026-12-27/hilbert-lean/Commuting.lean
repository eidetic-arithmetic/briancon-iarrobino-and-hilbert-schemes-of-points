import MatrixChart
namespace HilbertQuarter.Commuting
open Dimension Monomial MatrixChart Jets Chart PolynomialMap Relations Transfer
variable {m e : Nat} {K : Type} [Lean.Grind.Field K]

theorem diamond {i j : Var m} {a b : Mon m} (h : step i a = step j b) :
    (i = j ∧ a = b) ∨ ∃ c, a = step j c ∧ b = step i c := by
  induction i with
  | last => cases j; cases a; cases b; simp [step] at *; exact .inl h
  | first =>
    cases a with | cons p x =>
    cases b with | cons q y =>
    cases j with
    | first => left; simp [step] at *; exact h
    | rest j =>
      simp only [step,Mon.cons.injEq] at h
      exact .inr ⟨.cons p y,by simp [step,h.2],by simp [step,h.1]⟩
  | rest i ih =>
    cases a with | cons p x =>
    cases b with | cons q y =>
    cases j with
    | first =>
      simp only [step,Mon.cons.injEq] at h
      exact .inr ⟨.cons q x,by simp [step,h.1],by simp [step,h.2]⟩
    | rest j =>
      simp only [step,Mon.cons.injEq] at h
      rcases ih h.2 with ⟨rfl,rfl⟩ | ⟨z,rfl,rfl⟩
      · left; simp [h.1]
      · exact .inr ⟨.cons p z,rfl,by simp [step,h.1]⟩

variable (L : Frame m e) (x : Cell L → K)
theorem distribute (i : Var m) (a : K) (v w : Col L → K) :
    mulRow L x i (fun c => a*v c+w c) =
    fun c => a*mulRow L x i v c + mulRow L x i w c := by
  funext c
  unfold mulRow
  rw [← lin]
  congr 2; funext b; grind

theorem zero (i : Var m) : mulRow L x i (fun _ => 0) = fun _ => 0 := by
  funext c
  apply zero_sum
  intro s; grind

def partialRow (v : Col L → K) (i : Var m) (l : List (Col L)) (c : Col L) :=
  sum (l.map fun b => v b * matrix L x i b c)

theorem exchange {p} (ok : equations L p x) (i j : Var m) (v : Col L → K) :
    mulRow L x j (mulRow L x i v) = mulRow L x i (mulRow L x j v) := by
  suffices ∀ l, mulRow L x j (partialRow L x v i l) =
      mulRow L x i (partialRow L x v j l) from this L.basis
  intro l
  induction l with
  | nil => exact (zero L x j).trans (zero L x i).symm
  | cons a l ih =>
    change mulRow L x j (fun c => v a * matrix L x i a c + partialRow L x v i l c) =
      mulRow L x i (fun c => v a * matrix L x j a c + partialRow L x v j l c)
    rw [distribute,distribute,ih]
    funext c
    rw [ok.1 i j a c]

def act (j : Fin e) (w : List (Var m)) (c : Col L) := (vec L j w c).atPt x

theorem act_cons (j : Fin e) (i : Var m) (w : List (Var m)) :
    act L x j (i::w) = mulRow L x i (act L x j w) := by
  funext c
  unfold act
  rw [vec,eval_list]
  rfl

theorem origin_deg (m : Nat) : deg (origin m) = 0 := by
  induction m <;> simp_all [origin,deg]

theorem independent {p} (ok : equations L p x) (j : Fin e)
    (n : Nat) (w v : List (Var m)) (hn : deg (run w) ≤ n) (h : run w = run v) :
    act L x j w = act L x j v := by
  induction n using Nat.strongRecOn generalizing w v with
  | ind n ih =>
    cases w with
    | nil =>
      cases v with
      | nil => rfl
      | cons i v =>
        have hh := congrArg deg h
        change deg (origin m) = deg (step i (run v)) at hh
        rw [origin_deg,rise] at hh; omega
    | cons i w =>
      change deg (step i (run w)) ≤ n at hn
      rw [rise] at hn
      cases v with
      | nil =>
        have hh := congrArg deg h
        change deg (step i (run w)) = deg (origin m) at hh
        rw [origin_deg,rise] at hh; omega
      | cons k v =>
        change step i (run w) = step k (run v) at h
        rw [act_cons,act_cons]
        rcases diamond h with ⟨rfl,eq⟩|⟨c,h1,h2⟩
        · rw [ih (deg (run w)) (by omega) w v (by omega) eq]
        obtain ⟨z,rfl⟩ := reached c
        have hv : deg (run v) < n := by rw [h2,rise]; rw [h1,rise] at hn; omega
        rw [ih (deg (run w)) (by omega) w (k::z) (by omega) h1,
            ih (deg (run v)) hv v (i::z) (by omega) h2,act_cons,act_cons,exchange L x ok]

theorem normal {p} (ok : equations L p x) (t : Term m e) (c : Col L) :
    nf L (applyMap (unpack L) x) t c = (evalTerm L t c).atPt x := by
  classical
  unfold nf
  split
  next h =>
    rw [ok.2.1 ⟨t,h⟩ c]
    unfold delta; split <;> split <;> grind
  next => rfl

theorem next {p} (ok : equations L p x) (hs : ordinary L)
    (t : Term m e) (i : Var m) (c : Col L) :
    nf L (applyMap (unpack L) x) (L.step i t) c =
      mulRow L x i (nf L (applyMap (unpack L) x) t) c := by
  rw [normal L x ok]
  unfold ordinary at hs
  rw [hs]
  have eq (z : Mon m) : run (word z) = z := Classical.choose_spec (reached z)
  have h : run (word (step i t.1)) = run (i :: word t.1) := by
    rw [eq]; change _ = step i (run (word t.1)); rw [eq]
  change act L x t.2 (word (step i t.1)) c = _
  rw [independent L x ok t.2 _ _ _ (Nat.le_refl _) h,act_cons]
  congr 2
  funext a; exact (normal L x ok t a).symm

theorem basis_action {p} (ok : equations L p x) (hs : ordinary L)
    (un : L.basis.Nodup) (all : ∀ a, a ∈ L.basis)
    (a : Col L) (i : Var m) (c : Col L) :
    nf L (applyMap (unpack L) x) (L.step i a.val) c = matrix L x i a c := by
  rw [next L x ok hs]
  exact lookup L _ a (fun s => matrix L x i s c) _ un (all _)

theorem unpacked {p} (ok : equations L p x) (hs : ordinary L)
    (un : L.basis.Nodup) (all : ∀ a, a ∈ L.basis) :
    locus L p (applyMap (unpack L) x) := by
  constructor
  · intro r i c
    rw [next L x ok hs]
    unfold mulRow
    congr 2
    funext s
    rw [basis_action L x ok hs un all]
    unfold nf
    rw [dite_eq_right r.property]
  · intro hp
    obtain ⟨cap,hc⟩ := ok.2.2 hp
    exact ⟨cap,fun t ht c => (normal L x ok t c).trans (hc t ht c)⟩

theorem roundtrip {p} (ok : equations L p x) (hs : ordinary L)
    (un : L.basis.Nodup) (all : ∀ a, a ∈ L.basis) :
    applyMap (pack L) (applyMap (unpack L) x) = x := by
  funext cell
  rcases cell with ⟨j|⟨i,a⟩,c⟩
  · change (coordinate L (origin m,j) c).atPt _ = _
    rw [coord_eval,normal L x ok]
    have eq : run (word (origin m)) = run ([] : List (Var m)) :=
      Classical.choose_spec (reached (origin m))
    exact congrFun (independent L x ok j _ _ _ (Nat.le_refl _) eq) c
  · exact (coord_eval L (L.step i a.val) c _).trans (basis_action L x ok hs un all a i c)

theorem chain_iff (p : Bool) (d : Nat) (hs : ordinary L) (un : L.basis.Nodup)
    (all : ∀ a, a ∈ L.basis) :
    chain (basic (locus (K := K) L p)) d ↔ chain (basic (equations (K := K) L p)) d :=
  ⟨transport _ _ (packed L hs un all p) (inverse L hs un all p),
   transport _ _ (fun y h => unpacked L y h hs un all) (fun y h => roundtrip L y h hs un all)⟩
end HilbertQuarter.Commuting
