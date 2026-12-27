import Chart
import Degeneration

namespace HilbertQuarter.Growth
open Chart Dimension Degeneration
variable {K X I : Type} [Lean.Grind.Field K]

/-- Independence of polynomial functions restricted to a locus. -/
def independentOn (S : X → Prop) (vs : List (X → K)) : Prop :=
  ∀ w nz, Combination vs w nz → (∀ x, S x → w x = 0) → ¬ nz

private theorem splitCombination {vs ts : List (X → K)} {w : X → K} {nz : Prop}
    (h : Combination (vs ++ ts) w nz) :
    ∃ a b : X → K, ∃ na nb : Prop,
      Combination vs a na ∧ Combination ts b nb ∧
      (∀ x, w x = a x + b x) ∧ (nz ↔ na ∨ nb) := by
  induction vs generalizing w nz with
  | nil =>
    exact ⟨_, _, _, _, .nil, h, fun x => by grind, by simp⟩
  | cons v vs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons c h =>
      obtain ⟨a,b,na,nb,ha,hb,eq,flag⟩ := ih h
      exact ⟨_,_,_,_,.cons c ha,hb,fun x => by have := eq x; grind, by grind⟩

private theorem liftProduct (f : X → K) (vs : List (X → K))
    {w : X → K} {nz : Prop}
    (h : Combination (vs.map fun v x => f x * v x) w nz) :
    ∃ b, Combination vs b nz ∧ ∀ x, w x = f x * b x := by
  induction vs generalizing w nz with
  | nil =>
    cases h
    exact ⟨_, .nil, fun x => by grind⟩
  | cons v vs ih =>
    rw [List.map_cons] at h
    cases h with
    | cons c h =>
      obtain ⟨b,hb,eq⟩ := ih h
      exact ⟨_,.cons c hb,fun x => by have := eq x; grind⟩

private theorem independentAppendProduct {S T : X → Prop} {f : X → K}
    {vs ts : List (X → K)} (ha : independentOn S vs) (hb : independentOn T ts)
    (inc : ∀ x, S x → T x) (zeroS : ∀ x, S x → f x = 0)
    (cancelT : ∀ b nb, Combination ts b nb →
      (∀ x, T x → f x * b x = 0) → ∀ x, T x → b x = 0) :
    independentOn T (vs ++ ts.map fun v x => f x * v x) := by
  intro w nz hw hzero hnz
  obtain ⟨a,b,na,nb,ha',hb',sum,flag⟩ := splitCombination hw
  obtain ⟨c,hc,prod⟩ := liftProduct f ts hb'
  have an : ¬ na := ha _ _ ha' (fun x hx => by
    have := hzero x (inc x hx)
    have := sum x
    have := prod x
    have := zeroS x hx
    grind)
  have bn : ¬ nb := hb _ _ hc (cancelT _ _ hc (fun x hx => by
    have := hzero x hx
    have := sum x
    have := prod x
    have := ha'.zero_of_trivial an x
    grind))
  exact (flag.mp hnz).elim an bn

/-- Syntactic upper bound on total degree. -/
def degree : Form K I → Nat
  | .c _ => 0
  | .x _ => 1
  | .add p q => max (degree p) (degree q)
  | .mul p q => degree p + degree q

variable {V : (I → K) → Prop}
abbrev ev (p : Form K I) (x : Subtype V) := p.atPt x.val

private theorem combinationForm (ps : List (Form K I)) {w : Subtype V → K} {nz}
    (h : Combination (ps.map ev) w nz) : ∃ p : Form K I, ∀ x, w x = ev p x := by
  induction ps generalizing w nz with
  | nil =>
    cases h
    exact ⟨.c 0, fun _ => rfl⟩
  | cons p ps ih =>
    rw [List.map_cons] at h
    cases h with
    | cons c h =>
      obtain ⟨q,eq⟩ := ih h
      exact ⟨.add (.mul (.c c) p) q,fun x => by simp only [Form.atPt,ev, ← eq x]⟩

private theorem cancelOn {T : Subtype V → Prop} (hT : irreducible (basic V) T)
    (f : Form K I) (nonzero : ∃ x, T x ∧ ev f x ≠ 0)
    (ps : List (Form K I)) (b : Subtype V → K) (nb : Prop)
    (hb : Combination (ps.map ev) b nb)
    (zero : ∀ x, T x → ev f x * b x = 0) (x : Subtype V) (hx : T x) :
    b x = 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨p,eq⟩ := combinationForm ps hb
  obtain ⟨y,hy,hyf,hyp⟩ := hT.2 (fun z => ev f z ≠ 0) (fun z => ev p z ≠ 0)
    ⟨f,fun _ => Iff.rfl⟩ ⟨p,fun _ => Iff.rfl⟩ nonzero ⟨x,hx,by change ev p x ≠ 0; rwa [← eq x]⟩
  have zy := zero y hy
  rw [eq y] at zy
  grind

private theorem separator {S T : Subtype V → Prop} (hS : closed (basic V) S)
    (step : ∃ x, T x ∧ ¬ S x) :
    ∃ f : Form K I, (∀ x, S x → ev f x = 0) ∧ ∃ x, T x ∧ ev f x ≠ 0 := by
  classical
  obtain ⟨x,hx,miss⟩ := step
  have h : ¬ closure (basic V) S x := fun hc => miss (hS x hc)
  unfold closure at h
  simp only [Classical.not_forall] at h
  obtain ⟨U,⟨f,eq⟩,ux,no⟩ := h
  exact ⟨f, fun y hy => Classical.byContradiction fun hn => no ⟨y,hy,(eq y).mpr hn⟩,
    x,hx,(eq x).mp ux⟩

private def amplify (f : Form K I) (ps : List (Form K I)) : Nat → List (Form K I)
  | 0 => ps
  | k+1 => ps ++ (amplify f ps k).map (Form.mul f)

omit [Lean.Grind.Field K] in
private theorem amplify_length (f : Form K I) (ps : List (Form K I)) (k : Nat) :
    (amplify f ps k).length = (k+1)*ps.length := by
  induction k with
  | zero => simp [amplify]
  | succ k ih =>
    simp only [amplify,List.length_append,List.length_map,ih,Nat.succ_mul]
    omega

omit [Lean.Grind.Field K] in
private theorem amplify_degree (f : Form K I) (ps : List (Form K I)) (n : Nat)
    (h : ∀ p ∈ ps, degree p ≤ n) (k : Nat) :
    ∀ p ∈ amplify f ps k, degree p ≤ n + k * degree f := by
  induction k with
  | zero => simpa [amplify]
  | succ k ih =>
    intro p hp
    simp only [amplify,List.mem_append,List.mem_map] at hp
    rcases hp with hp | ⟨q,hq,rfl⟩
    · have := h p hp
      omega
    · have := ih q hq
      simp only [degree,Nat.succ_mul]
      omega

private theorem amplify_independent {S T : Subtype V → Prop}
    (hT : irreducible (basic V) T) (inc : ∀ x, S x → T x)
    (f : Form K I) (zero : ∀ x, S x → ev f x = 0)
    (nonzero : ∃ x, T x ∧ ev f x ≠ 0)
    (ps : List (Form K I)) (hs : independentOn S (ps.map ev)) (k : Nat) :
    independentOn T ((amplify f ps k).map ev) := by
  induction k with
  | zero =>
    intro w nz hw hz
    exact hs _ _ hw (fun x hx => hz x (inc x hx))
  | succ k ih =>
    simp only [amplify,List.map_append,List.map_map]
    change independentOn T
      (ps.map ev ++ ((amplify f ps k).map (fun p => fun x => ev f x * ev p x)))
    have h := independentAppendProduct hs ih inc zero (cancelOn hT f nonzero (amplify f ps k))
    simpa only [List.map_map,Function.comp_def] using h

theorem chain_independent {d : Nat} (h : chain (basic V) d) :
    ∃ M : Nat, ∀ k, ∃ ps : List (Form K I), ps.length = (k+1)^d ∧
      (∀ p ∈ ps, degree p ≤ k*M) ∧ independentOn (fun _ : Subtype V => True) (ps.map ev) := by
  obtain ⟨C,hC,step⟩ := h
  have build (i : Nat) (hi : i ≤ d) :
      ∃ M : Nat, ∀ k, ∃ ps : List (Form K I), ps.length = (k+1)^i ∧
        (∀ p ∈ ps, degree p ≤ k*M) ∧ independentOn (C i) (ps.map ev) := by
    induction i with
    | zero =>
      obtain ⟨x,hx⟩ := (hC 0 (by omega)).2.1
      refine ⟨0,fun k => ⟨[.c 1],by simp,by simp [degree],?_⟩⟩
      intro w nz hw hz
      cases hw with
      | cons c hw =>
        cases hw
        have := hz x hx
        change c * 1 + 0 = 0 at this
        grind
    | succ i ih =>
      have hid : i < d := by omega
      obtain ⟨M,hm⟩ := ih (by omega)
      obtain ⟨f,zero,nonzero⟩ := separator (hC i (by omega)).1 (step i hid).2
      refine ⟨M + degree f,fun k => ?_⟩
      obtain ⟨ps,len,deg,indep⟩ := hm k
      refine ⟨amplify f ps k,?_,?_,
        amplify_independent (hC _ hi).2 (step i hid).1 f zero nonzero ps indep k⟩
      · rw [amplify_length,len,Nat.pow_succ,Nat.mul_comm]
      · rw [Nat.mul_add]
        exact amplify_degree f ps _ deg k
  obtain ⟨M,hm⟩ := build d (Nat.le_refl _)
  refine ⟨M,fun k => ?_⟩
  obtain ⟨ps,len,deg,hi⟩ := hm k
  exact ⟨ps,len,deg,fun w nz hw hz => hi w nz hw (fun x _ => hz x trivial)⟩
/-- A bound for the rank of the degree-at-most-j polynomial evaluation map. -/
def evaluationLE (V : (I → K) → Prop) (h : Nat → Nat) : Prop :=
  ∀ j (ps : List (Form K I)), (∀ p ∈ ps, degree p ≤ j) →
    independentOn (fun _ : Subtype V => True) (ps.map ev) → ps.length ≤ h j

/-- For a chain of length d the polynomial evaluation ranks cannot grow
with an exponent strictly below d. -/
theorem chain_le_growth {d e : Nat} {h : Nat → Nat}
    (chainV : chain (basic V) d) (evalBound : evaluationLE V h)
    (growth : growthLE h e) : d ≤ e := by
  obtain ⟨M,hm⟩ := chain_independent chainV
  obtain ⟨A,N,hA⟩ := growth
  apply Classical.byContradiction
  intro hde
  let k := N + A*(M+1)^e + 1
  let scale := M+1
  obtain ⟨ps,len,deg,indep⟩ := hm k
  have bound : (k+1)^d ≤ h (k*scale) := by
    rw [← len]
    apply evalBound _ _ _ indep
    intro p hp
    exact Nat.le_trans (deg p hp) (Nat.mul_le_mul_left k (by omega))
  have hn : N ≤ k*scale := calc
    N ≤ k := by dsimp [k]; omega
    _ = k*1 := (Nat.mul_one k).symm
    _ ≤ k*scale := Nat.mul_le_mul_left k (by dsimp [scale]; omega)
  have hdegree : k*scale+1 ≤ (k+1)*scale := by
    simp only [Nat.succ_mul]
    exact Nat.add_le_add_left (by dsimp [scale]; omega) _
  have hupper : (k+1)^d ≤ (k+1)^e * (A*scale^e) := calc
    _ ≤ h (k*scale) := bound
    _ ≤ A * (k*scale+1)^e := hA _ hn
    _ ≤ A * ((k+1)*scale)^e := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hdegree e)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl
  have hlower : (k+1)^e * (k+1) ≤ (k+1)^d := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlarge : A*scale^e < k+1 := by dsimp [k,scale]; omega
  have hpos : 0 < (k+1)^e := Nat.pow_pos (by omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans hlower hupper)) (Nat.mul_lt_mul_of_pos_left hlarge hpos)

private theorem sweep_zero (i : X) (v : X → K) {vs : List (X → K)}
    {w : X → K} {nz : Prop} (h : Combination (vs.map (sweep v i)) w nz) :
    w i = 0 := by
  induction vs generalizing w nz with
  | nil => cases h; rfl
  | cons u us ih =>
    rw [List.map_cons] at h
    cases h with
    | cons c h =>
      have := ih h
      unfold sweep
      grind

private theorem length_le_coordinates [BEq X] [LawfulBEq X] (vs : List (X → K))
    (is : List X) (h : independentOn (fun j => j ∈ is) vs) :
    vs.length ≤ is.length := by
  match vs with
  | [] => simp
  | v::vs =>
    obtain ⟨i,hi,hvi⟩ : ∃ i ∈ is, v i ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨w,nz,hw,hzero⟩ := zeros vs
      apply h _ _ (.cons 1 hw) _ (.inl (by grind))
      intro j hj
      have hv : v j = 0 := Classical.byContradiction fun hv => hn ⟨j,hj,hv⟩
      have := hzero j
      grind
    have reduced : independentOn (fun j => j ∈ is.erase i) (vs.map (sweep v i)) := by
      intro w nz hw hzero hnz
      have zero' : ∀ j ∈ is, w j = 0 := by
        intro j hj
        by_cases e : j = i
        · subst j
          exact sweep_zero _ _ hw
        · exact hzero j ((List.mem_erase_of_ne e).mpr hj)
      obtain ⟨z,hz,eq⟩ := lift_swept v i vs hw
      apply h _ _ (.cons (-(z i)/v i) hz) _ (.inr hnz)
      intro j hj
      have hj' := zero' j hj
      rw [← eq] at hj'
      unfold sweep at hj'
      grind
    have ub := length_le_coordinates _ (is.erase i) reduced
    simp only [List.length_map,List.length_erase_of_mem hi] at ub
    have pos : 0 < is.length := List.length_pos_of_mem hi
    simp only [List.length_cons]
    omega
termination_by vs.length
decreasing_by simp

private theorem length_le_width {n : Nat} {vs : List (Fin n → K)}
    (h : Independent vs) : vs.length ≤ n := by
  have ub := length_le_coordinates vs (List.finRange n) (fun w nz hw hz =>
    h w nz hw (fun j => hz j (by simp)))
  simpa using ub

private theorem mapCombination {J : Type} (eval : (X → K) → (J → K))
    (evZero : eval (fun _ => 0) = (fun _ => 0))
    (evLinear : ∀ (c : K) a b,
      eval (fun j => c*a j + b j) = fun x => c*eval a x + eval b x)
    {vs : List (X → K)} {w : X → K} {nz : Prop}
    (h : Combination vs w nz) : Combination (vs.map eval) (eval w) nz := by
  induction h with
  | nil => rw [evZero]; exact .nil
  | cons c h ih => rw [evLinear,List.map_cons]; exact .cons c ih

private theorem combinationZero {vs : List (X → K)} {w : X → K}
    {nz : Prop} (h : Combination vs w nz) (hn : ∀ v ∈ vs, ∀ x, v x = 0) :
    ∀ x, w x = 0 := by
  induction h with
  | nil => intro x; rfl
  | @cons v vs w nz c h ih =>
    intro x
    have v0 := hn v (by simp) x
    have w0 := ih (fun u hu => hn u (by simp [hu])) x
    grind

omit [Lean.Grind.Field K] in
private theorem liftList {J : Type} (eval : (X → K) → J) (ps : List J)
    (h : ∀ p ∈ ps, ∃ v, eval v = p) :
    ∃ vs : List (X → K), vs.map eval = ps := by
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨v,hv⟩ := h p (by simp)
    obtain ⟨vs,hvs⟩ := ih (fun p hp => h p (by simp [hp]))
    exact ⟨v::vs,by simp [hv,hvs]⟩

/-- Independent functions represented by coefficient vectors contribute
independent rows modulo the given equations. -/
theorem evaluation_le_hasHF {R J : Type} {n h : Nat} (A : R → Fin n → K)
    (hf : hasHF A h) (eval : (Fin n → K) → J → K)
    (evZero : eval (fun _ => 0) = (fun _ => 0))
    (evLinear : ∀ (c : K) a b,
      eval (fun j => c*a j + b j) = fun x => c*eval a x + eval b x)
    (vanishes : ∀ i x, eval (A i) x = 0)
    (ps : List (J → K)) (hi : Independent ps)
    (represented : ∀ p ∈ ps, ∃ v, eval v = p) : ps.length ≤ h := by
  obtain ⟨xs,hxs,len⟩ := hf.2
  obtain ⟨vs,hvs⟩ := liftList eval ps represented
  have joined : Independent (xs.map A ++ vs) := by
    intro w nz hw hw0 hnz
    obtain ⟨a,b,na,nb,ha,hb,eq,flag⟩ := splitCombination hw
    have eb := mapCombination eval evZero evLinear hb
    rw [hvs] at eb
    have ea : ∀ x, eval a x = 0 :=
      combinationZero (mapCombination eval evZero evLinear ha) (by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hi
        exact vanishes r)
    have nb0 : ¬ nb := hi _ _ eb (fun x => by
      have we : (fun j => (1:K)*a j + b j) = (fun _ => 0) := by
        funext j
        have := eq j
        have := hw0 j
        grind
      have he := congrFun (evLinear 1 a b) x
      rw [we,evZero] at he
      have := ea x
      grind)
    have na0 : ¬ na := hxs _ _ ha (fun j => by
      have := hb.zero_of_trivial nb0 j
      have := eq j
      have := hw0 j
      grind)
    exact (flag.mp hnz).elim na0 nb0
  have ub := length_le_width joined
  have lvs := congrArg List.length hvs
  simp only [List.length_append,List.length_map] at ub lvs
  omega

/-- Homogeneous presentations bound chains on any affine chart whose
polynomial evaluations lift to the specified homogeneous coefficient rows. -/
theorem chain_le_presented_growth {d e : Nat} {h n : Nat → Nat}
    {R : Nat → Type} (A : ∀ j, R j → Fin (n j) → K)
    (evs : ∀ j, (Fin (n j) → K) → Subtype V → K)
    (hf : ∀ j, hasHF (A j) (h j))
    (evZero : ∀ j, evs j (fun _ => 0) = (fun _ => 0))
    (evLinear : ∀ j (c : K) a b,
      evs j (fun i => c*a i + b i) = fun x => c*evs j a x + evs j b x)
    (vanishes : ∀ j i x, evs j (A j i) x = 0)
    (represented : ∀ j (p : Form K I), degree p ≤ j → ∃ v, evs j v = ev p)
    (chainV : chain (basic V) d) (growth : growthLE h e) : d ≤ e := by
  apply chain_le_growth chainV _ growth
  intro j ps deg ind
  have hi : Independent (ps.map ev) :=
    fun w nz hw hz => ind w nz hw (fun x _ => hz x)
  rw [← List.length_map (f := fun p : Form K I => (ev p : Subtype V → K))]
  apply evaluation_le_hasHF (A j) (hf j) (evs j) (evZero j) (evLinear j) (vanishes j) _ hi
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact represented j q (deg q hq)

/-- A polynomial degeneration bounds the length of affine dimension
chains using the Hilbert growth of its special fiber. The chart is
embedded in a nonzero fiber by the homogeneous evaluation maps. -/
theorem chain_le_special_growth {d e : Nat} {ordinary special n : Nat → Nat}
    {R : Nat → Type} (u : Nat → K) (hu : Function.Injective u)
    (M : ∀ j, R j → Fin (n j) → Line.Expr K) (t : K) (ht : t ≠ 0)
    (punctured : ∀ j a, a ≠ 0 → hasHF (specialize a ∘ M j) (ordinary j))
    (atZero : ∀ j, hasHF (specialize 0 ∘ M j) (special j))
    (evs : ∀ j, (Fin (n j) → K) → Subtype V → K)
    (evZero : ∀ j, evs j (fun _ => 0) = (fun _ => 0))
    (evLinear : ∀ j (c : K) a b,
      evs j (fun i => c*a i + b i) = fun x => c*evs j a x + evs j b x)
    (vanishes : ∀ j i x, evs j (specialize t (M j i)) x = 0)
    (represented : ∀ j (p : Form K I), degree p ≤ j → ∃ v, evs j v = ev p)
    (chainV : chain (basic V) d) (growth : growthLE special e) : d ≤ e :=
  chain_le_presented_growth (fun j => specialize t ∘ M j) evs (fun j => punctured j t ht)
    evZero evLinear vanishes represented chainV
    (growth_specializes u hu R n M ordinary special punctured atZero e growth)

end HilbertQuarter.Growth
