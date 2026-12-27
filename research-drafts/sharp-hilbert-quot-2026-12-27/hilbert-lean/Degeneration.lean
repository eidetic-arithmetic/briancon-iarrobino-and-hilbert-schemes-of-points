import Line
namespace HilbertQuarter.Degeneration
open Line
variable {K J : Type} [Lean.Grind.Field K]

/-- The last argument records whether a coefficient is nonzero. -/
inductive Combination : List (J → K) → (J → K) → Prop → Prop where
| nil : Combination [] (fun _ => 0) False
| cons {v : J → K} {vs : List (J → K)} {w : J → K} {nz : Prop}
    (c : K) (h : Combination vs w nz) :
    Combination (v::vs) (fun j => c*v j + w j) (c ≠ 0 ∨ nz)

def Independent (vs : List (J → K)) : Prop :=
  ∀ w nz, Combination vs w nz → (∀ j, w j = 0) → ¬ nz

def sweep (v : J → K) (i : J) (w : J → K) (j : J) := v i*w j - w i*v j

theorem sweep_add (v : J → K) (i : J) (c : K) (w z : J → K) :
    sweep v i (fun j => c*w j + z j) =
      (fun j => c*sweep v i w j + sweep v i z j) := by
  funext j; unfold sweep; grind

theorem Combination.push {vs : List (J → K)} {w : J → K} {nz : Prop}
    (h : Combination vs w nz) (v : J → K) (i : J) :
    Combination (vs.map (sweep v i)) (sweep v i w) nz := by
  induction h with
  | nil =>
    rw [show sweep v i (fun _ => 0) = (fun _ => 0) by funext; unfold sweep; grind]
    exact .nil
  | cons c h ih =>
    rw [List.map_cons,sweep_add]
    exact .cons c ih

theorem lift_swept (v : J → K) (i : J) (vs : List (J → K))
    {w : J → K} {nz : Prop} (h : Combination (vs.map (sweep v i)) w nz) :
    ∃ z, Combination vs z nz ∧ sweep v i z = w := by
  induction vs generalizing w nz with
  | nil =>
    cases h
    exact ⟨_, .nil,by funext; unfold sweep; grind⟩
  | cons x xs ih =>
    rw [List.map_cons] at h
    cases h with
    | cons c h =>
      obtain ⟨z,hz,rfl⟩ := ih h
      exact ⟨_, .cons c hz,sweep_add v i c x z⟩

theorem Combination.zero_of_trivial {vs : List (J → K)} {w : J → K} {nz : Prop}
    (h : Combination vs w nz) (hn : ¬nz) (j : J) : w j = 0 := by
  induction h with
  | nil => rfl
  | cons c h ih =>
    have hh := ih (fun h => hn (.inr h))
    have hc : c = 0 := Classical.byContradiction fun h => hn (.inl h)
    grind

theorem zeros (vs : List (J → K)) : ∃ w nz, Combination vs w nz ∧ ∀ j, w j = 0 := by
  induction vs with
  | nil => exact ⟨_,_,.nil,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨w,nz,hz,hw⟩ := ih
    exact ⟨_,_,.cons 0 hz,fun j => by have := hw j; grind⟩

theorem pivot {v : J → K} {vs : List (J → K)} (h : Independent (v::vs)) :
    ∃ i, v i ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  have hv (j : J) : v j = 0 := Classical.byContradiction fun hd => hn ⟨j,hd⟩
  obtain ⟨w,nz,hz,hw⟩ := zeros vs
  exact h _ _ (.cons 1 hz) (fun j => by have := hw j; have := hv j; grind) (.inl (by grind))

theorem reduce {v : J → K} {vs : List (J → K)} (h : Independent (v::vs)) (i : J)
    (hi : v i ≠ 0) : Independent (vs.map (sweep v i)) := by
  intro w nz hw hz hn
  obtain ⟨x,hx,rfl⟩ := lift_swept v i vs hw
  apply h _ _ (.cons (-(x i)/(v i)) hx) _ (.inr hn)
  intro j
  have hh := hz j
  unfold sweep at hh
  grind

theorem restore {v : J → K} {vs : List (J → K)} (i : J) (hi : v i ≠ 0)
    (h : Independent (vs.map (sweep v i))) : Independent (v::vs) := by
  intro w nz hw hz
  cases hw with
  | @cons _ _ z flag c hc =>
    have hn : ¬ flag := by
      apply h _ _ (hc.push v i)
      intro j
      have a := hz i
      have b := hz j
      unfold sweep
      grind
    have z0 := hc.zero_of_trivial hn i
    have hz0 := hz i
    grind

def specialize (t : K) (p : J → Expr K) (j : J) := (p j).eval t

/-- Division-free elimination preserves polynomial dependence on the parameter. -/
def condense (p : J → Expr K) (i : J) (q : J → Expr K) (j : J) : Expr K :=
  .add (.mul (p i) (q j)) (.mul (.const (-1)) (.mul (q i) (p j)))

theorem commute (p : J → Expr K) (i : J) (qs : List (J → Expr K)) (t : K) :
    (qs.map (condense p i)).map (specialize t) =
      (qs.map (specialize t)).map (sweep (specialize t p) i) := by
  suffices specialize t ∘ condense p i = sweep (specialize t p) i ∘ specialize t by
    simp only [List.map_map,this]
  funext q j
  simp only [Function.comp_apply,specialize,condense,Expr.eval,sweep]
  grind

theorem persists (u : Nat → K) (hu : Function.Injective u) (a : K)
    (ps : List (J → Expr K)) (ha : Independent (ps.map (specialize a))) :
    ∃ N, ∀ n ≥ N, Independent (ps.map (specialize (u n))) := by
  match ps with
  | [] =>
    refine ⟨0,?_⟩
    intro n hn w nz hw _
    cases hw
    exact id
  | p::qs =>
    rw [List.map_cons] at ha
    obtain ⟨i,hi⟩ := pivot ha
    obtain ⟨A,hA⟩ := eventually_ne (p i) u hu a hi
    have h := reduce ha i hi
    rw [← commute] at h
    obtain ⟨B,hB⟩ := persists u hu a (qs.map (condense p i)) h
    refine ⟨A+B,?_⟩
    intro n hn
    have h' := hB n (by omega)
    rw [commute] at h'
    rw [List.map_cons]
    exact restore i (hA n (by omega)) h'
termination_by ps.length
decreasing_by simp

/-- The rows can be indexed by any type, including a generating family
of degree-D multiples of homogeneous equations. Rank at most r means all
independent finite selections have length at most r. -/
def rankLE {R : Type} (M : R → J → K) (r : Nat) :=
  ∀ xs : List R, Independent (xs.map M) → xs.length ≤ r

theorem specialize_rank {R : Type} (M : R → J → Expr K) (u : Nat → K)
    (hu : Function.Injective u) (r : Nat)
    (h : ∀ t : K, t ≠ 0 → rankLE (specialize t ∘ M) r) :
    rankLE (specialize 0 ∘ M) r := by
  intro xs hx
  rw [← List.map_map] at hx
  obtain ⟨N,hN⟩ := persists u hu 0 (xs.map M) hx
  obtain ⟨A,hA⟩ := eventually_ne Expr.var u hu 1 (by simp only [Expr.eval]; grind)
  apply h (u (A+N)) (hA _ (by omega)) xs
  rw [← List.map_map]
  exact hN _ (by omega)

theorem rescaled_relation {R : Type} (A : R → J → K) (a : R → K) (b : J → K)
    (ha : ∀ i, a i ≠ 0) (xs : List R) {w : J → K} {nz : Prop}
    (h : Combination (xs.map A) w nz) :
    Combination (xs.map fun i j => a i * b j * A i j) (fun j => b j*w j) nz := by
  induction xs generalizing w nz with
  | nil =>
    cases h
    rw [show (fun j => b j * 0) = (fun _ => 0) by funext; grind]
    exact .nil
  | cons i xs ih =>
    rw [List.map_cons] at h ⊢
    cases h with
    | @cons _ _ z flag c hc =>
      have u := ha i
      have he : (fun j => b j * (c * A i j + z j)) =
          (fun j => c / a i * (a i * b j * A i j) + b j * z j) := by
        funext j
        grind
      have hp : (c ≠ 0 ∨ flag) = (c / a i ≠ 0 ∨ flag) := by
        apply propext
        grind
      rw [he,hp]
      exact .cons _ (ih hc)

theorem rank_rescale {R : Type} (A : R → J → K) (r : Nat) (h : rankLE A r)
    (a : R → K) (b : J → K) (ha : ∀ i, a i ≠ 0) :
    rankLE (fun i j => a i * b j * A i j) r := by
  intro xs hx
  apply h xs
  intro w nz hw zero
  exact hx _ _ (rescaled_relation A a b ha xs hw) (fun j => by rw [zero j]; grind)

/-- Specialization of a grading-preserving torus family. Choose a polynomial
matrix M whose evaluation away from zero is obtained from A by invertible
row scalings and column scalings. The rank of M(0) cannot exceed that of A. -/
theorem torus_rank {R : Type} (A : R → J → K) (M : R → J → Expr K)
    (u : Nat → K) (hu : Function.Injective u)
    (orbit : ∀ t : K, t ≠ 0 → ∃ a : R → K, ∃ b : J → K,
      (∀ i, a i ≠ 0) ∧ ∀ i j, (M i j).eval t = a i * b j * A i j)
    (r : Nat) (hr : rankLE A r) : rankLE (specialize 0 ∘ M) r := by
  apply specialize_rank M u hu
  intro t ht
  obtain ⟨a,b,ha,eq⟩ := orbit t ht
  rw [show specialize t ∘ M = (fun i j => a i * b j * A i j) from funext (fun i => funext (eq i))]
  exact rank_rescale A r hr a b ha

def power : Nat → Expr K
  | 0 => .const 1
  | n+1 => .mul (power n) .var

theorem eval_power (t : K) (n : Nat) : (power n).eval t = t^n := by
  induction n with
  | zero => rw [power,Expr.eval,Lean.Grind.Semiring.pow_zero]
  | succ n ih => rw [power,Expr.eval,Expr.eval,ih,Lean.Grind.Semiring.pow_succ]

theorem power_nonzero {t : K} (ht : t ≠ 0) (n : Nat) : t^n ≠ 0 := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; grind

variable {R : Type}

/-- The least column weight of each nonzero row is specified by lo.
A zero row may have any specified weight. Ties are retained. -/
def initial (A : R → J → K) (lo : R → Nat) (wt : J → Nat) (i : R) (j : J) :=
  if lo i = wt j then A i j else 0

def deformation (A : R → J → K) (lo : R → Nat) (wt : J → Nat) (i : R) (j : J) : Expr K :=
  .mul (power (wt j - lo i)) (.const (A i j))

theorem initial_rank (u : Nat → K) (hu : Function.Injective u)
    (A : R → J → K) (lo : R → Nat) (wt : J → Nat)
    (supp : ∀ i j, A i j ≠ 0 → lo i ≤ wt j)
    (r : Nat) (hr : rankLE A r) : rankLE (initial A lo wt) r := by
  have eq : initial A lo wt = specialize 0 ∘ deformation A lo wt := by
    funext i j
    simp only [initial,Function.comp_apply,specialize,deformation,Expr.eval,eval_power]
    by_cases h : A i j = 0
    · split <;> grind
    have hl := supp i j h
    split
    next he =>
      rw [he,Nat.sub_self,Lean.Grind.Semiring.pow_zero]
      grind
    next hn =>
      obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show wt j-lo i ≠ 0 by omega)
      rw [he,Lean.Grind.Semiring.pow_succ]
      grind
  rw [eq]
  apply torus_rank A _ u hu _ r hr
  intro t ht
  refine ⟨fun i => (t^(lo i))⁻¹,fun j => t^(wt j),?_,?_⟩
  · intro i
    have h := Lean.Grind.Field.inv_mul_cancel (power_nonzero ht (lo i))
    grind
  intro i j
  simp only [deformation,Expr.eval,eval_power]
  by_cases h : A i j = 0
  · grind
  have hl := supp i j h
  have hp : t^(wt j) = t^(lo i) * t^(wt j-lo i) := by
    rw [← Lean.Grind.Semiring.pow_add,Nat.add_sub_of_le hl]
  have hh := Lean.Grind.Field.inv_mul_cancel (power_nonzero ht (lo i))
  grind

/-- In homogeneous degree d, the columns are the degree-d monomials.
The rows consist of all degree-d multiples of the homogeneous generators.
h is the ambient width minus the largest independent row count. -/
def hasHF {n : Nat} (A : R → Fin n → K) (h : Nat) :=
  rankLE A (n-h) ∧ ∃ xs : List R, Independent (xs.map A) ∧ xs.length+h=n

theorem hf_specializes {n : Nat} (u : Nat → K) (hu : Function.Injective u)
    (M : R → Fin n → Expr K) (ordinary special : Nat)
    (punctured : ∀ t : K, t ≠ 0 → hasHF (specialize t ∘ M) ordinary)
    (at_zero : hasHF (specialize 0 ∘ M) special) : ordinary ≤ special := by
  obtain ⟨xs,hxs,hlen⟩ := at_zero.2
  have r := specialize_rank M u hu (n-ordinary) (fun t ht => (punctured t ht).1) xs hxs
  obtain ⟨ys,_,hy⟩ := (punctured 1 (by grind)).2
  omega

theorem hf_initial {n : Nat} (u : Nat → K) (hu : Function.Injective u)
    (A : R → Fin n → K) (lo : R → Nat) (wt : Fin n → Nat)
    (supp : ∀ i j, A i j ≠ 0 → lo i ≤ wt j)
    (ordinary special : Nat) (ho : hasHF A ordinary)
    (hs : hasHF (initial A lo wt) special) : ordinary ≤ special := by
  obtain ⟨xs,hxs,hlen⟩ := hs.2
  have r := initial_rank u hu A lo wt supp (n-ordinary) ho.1 xs hxs
  obtain ⟨ys,_,hy⟩ := ho.2
  omega

/-- Upper bound on Hilbert polynomial growth of a graded quotient.
For a nonempty projective scheme this is the projective dimension bound
via the Hilbert polynomial theorem. That identification is external. -/
def growthLE (h : Nat → Nat) (d : Nat) :=
  ∃ C N : Nat, ∀ j ≥ N, h j ≤ C * (j+1)^d

/-- Semicontinuity under a polynomial family of homogeneous presentations
with constant Hilbert function off zero. No radical or saturation is taken.
This permits special fibers with nilpotents. -/
theorem growth_specializes (u : Nat → K) (hu : Function.Injective u)
    (rows : Nat → Type) (cols : Nat → Nat)
    (M : ∀ j, rows j → Fin (cols j) → Expr K) (ordinary special : Nat → Nat)
    (punctured : ∀ j t, t ≠ 0 → hasHF (specialize t ∘ M j) (ordinary j))
    (at_zero : ∀ j, hasHF (specialize 0 ∘ M j) (special j))
    (d : Nat) (bound : growthLE special d) : growthLE ordinary d := by
  obtain ⟨C,N,h⟩ := bound
  refine ⟨C,N,?_⟩
  intro j hj
  exact Nat.le_trans (hf_specializes u hu (M j) _ _ (punctured j) (at_zero j)) (h j hj)

end HilbertQuarter.Degeneration
