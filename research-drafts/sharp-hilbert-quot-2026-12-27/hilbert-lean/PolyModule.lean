import ChartPoints

/-!
# The free polynomial module and the punctual power

Terms are actual elements of the free polynomial module.  The condition
on words of length n is equivalent to containing m^n times that module.
A commuting action defines an evaluation map with a polynomial submodule
as kernel.
-/
noncomputable section

namespace HilbertQuarter.PolyModule
open Monomial MatrixChart ChartRing ChartPoints MvPolynomial
open scoped Pointwise

variable {A : Type*} [CommRing A] {m e : ℕ}

abbrev Pol (A : Type*) [CommRing A] (m : ℕ) := MvPolynomial (Var m) A
abbrev Free (A : Type*) [CommRing A] (m e : ℕ) := Fin e → Pol A m
abbrev Kernel (A : Type*) [CommRing A] (m e : ℕ) := Submodule (Pol A m) (Free A m e)
abbrev gen (A : Type*) [CommRing A] (m e : ℕ) := Pi.basisFun (Pol A m) (Fin e)

def vector (A : Type*) [CommRing A] (j : Fin e) : List (Var m) → Free A m e
  | [] => gen A m e j
  | i :: w => (X i : Pol A m) • vector A j w

def term (A : Type*) [CommRing A] (a : Term m e) : Free A m e :=
  vector A a.2 (word a.1)

theorem independent (j : Fin e) (n : ℕ) (w v : List (Var m))
    (hn : deg (run w) ≤ n) (h : run w = run v) : vector A j w = vector A j v := by
  induction n using Nat.strongRecOn generalizing w v with
  | ind n ih =>
    have len : w.length = v.length := by rw [← deg_run,← deg_run,h]
    cases w with
    | nil =>
      have : v = [] := List.length_eq_zero_iff.mp len.symm
      rw [this]
    | cons i w =>
      change deg (step i (run w)) ≤ n at hn
      rw [rise] at hn
      cases v with
      | nil => simp at len
      | cons k v =>
        change step i (run w) = step k (run v) at h
        rw [vector,vector]
        rcases Commuting.diamond h with ⟨rfl,eq⟩ | ⟨c,h1,h2⟩
        · rw [ih (deg (run w)) (by omega) w v (by omega) eq]
        obtain ⟨z,rfl⟩ := reached c
        have hv : deg (run v) < n := by rw [h2,rise]; rw [h1,rise] at hn; omega
        rw [ih (deg (run w)) (by omega) w (k::z) (by omega) h1,
            ih (deg (run v)) hv v (i::z) (by omega) h2,vector,vector,smul_comm]

@[simp] theorem term_run (j : Fin e) (w : List (Var m)) :
    term A (run w,j) = vector A j w :=
  independent j _ _ _ le_rfl (Classical.choose_spec (reached _))

theorem term_step (i : Var m) (a : Term m e) :
    term A (Monomial.step i a.1,a.2) = (X i : Pol A m) • term A a := by
  obtain ⟨b,j⟩ := a
  obtain ⟨w,rfl⟩ := reached b
  change term A (run (i :: w),j) = (X i : Pol A m) • term A (run w,j)
  rw [term_run,term_run,vector]

def maximal (A : Type*) [CommRing A] (m : ℕ) : Ideal (Pol A m) :=
  Ideal.span (Set.range X)

def power (A : Type*) [CommRing A] (m e n : ℕ) : Kernel A m e :=
  maximal A m ^ n • (⊤ : Kernel A m e)

theorem span_power (n : ℕ) : power A m e n =
    Submodule.span (Pol A m) {y | ∃ j w, List.length w = n ∧ vector A j w = y} := by
  induction n with
  | zero =>
    rw [power,pow_zero,Ideal.one_eq_top,Submodule.top_smul]
    rw [show {y : Free A m e | ∃ j w, List.length w = 0 ∧ vector A j w = y} =
      Set.range (gen A m e) by ext; simp [vector]]
    exact (gen A m e).span_eq.symm
  | succ n ih =>
    rw [power,pow_succ',Submodule.mul_smul]
    change maximal A m • power A m e n = _
    rw [ih,maximal,Submodule.span_smul_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,w,hw,rfl⟩,rfl⟩
      exact ⟨j,i::w,by simp [hw],rfl⟩
    · rintro ⟨j,_|⟨i,w⟩,hw,rfl⟩
      · simp at hw
      exact ⟨_,⟨i,rfl⟩,_,⟨j,w,by simpa using hw,rfl⟩,rfl⟩

theorem power_le (n : ℕ) (N : Kernel A m e) :
    power A m e n ≤ N ↔ ∀ j w, List.length w = n → vector A j w ∈ N := by
  rw [span_power,Submodule.span_le]
  exact ⟨fun h j w hw => h ⟨j,w,hw,rfl⟩,by
    rintro h _ ⟨j,w,hw,rfl⟩
    exact h j w hw⟩

section Representation
variable {V : Type*} [AddCommGroup V] [Module A V]
    (T : Var m → Module.End A V) (hc : ∀ i j, Commute (T i) (T j))
    (v : Fin e → V)

def realization (hc : ∀ i j, Commute (T i) (T j)) :
    {f : Pol A m →ₐ[A] Module.End A V // ∀ i, f (X i) = T i} := by
  have h : (Set.range T).Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hc i j
  let B := Algebra.adjoin A (Set.range T)
  letI : IsMulCommutative B := Algebra.isMulCommutative_adjoin A h
  letI : CommSemiring B := { (inferInstance : Semiring B) with mul_comm := mul_comm' }
  refine ⟨B.val.comp (aeval (fun i => (⟨T i,Algebra.subset_adjoin (Set.mem_range_self _)⟩ : B))), ?_⟩
  intro i
  rw [AlgHom.comp_apply,aeval_X]
  rfl

def rep (hc : ∀ i j, Commute (T i) (T j)) : Pol A m →ₐ[A] Module.End A V :=
  (realization T hc).val

@[simp] theorem rep_X (i : Var m) : rep T hc (X i) = T i :=
  (realization T hc).property i

def read (hc : ∀ i j, Commute (T i) (T j)) (v : Fin e → V) :
    Free A m e →ₗ[A] V where
  toFun f := ∑ j, rep T hc (f j) (v j)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.smul_sum]

theorem read_smul (r : Pol A m) (f : Free A m e) :
    read T hc v (r • f) = rep T hc r (read T hc v f) := by
  simp [read,Pi.smul_apply,smul_eq_mul,mul_apply_eq_comp,map_sum]

@[simp] theorem read_gen (j : Fin e) : read T hc v (gen A m e j) = v j := by
  classical
  change ∑ k, rep T hc (gen A m e j k) (v k) = v j
  rw [Finset.sum_eq_single j]
  · simp [gen,Pi.basisFun_apply]
  · intro k _ hk
    simp [gen,Pi.basisFun_apply,hk]
  · simp

@[simp] theorem read_vector (j : Fin e) (w : List (Var m)) :
    read T hc v (vector A j w) = applyWord T (v j) w := by
  induction w with
  | nil => exact read_gen T hc v j
  | cons i w ih => rw [vector,read_smul,rep_X,ih,applyWord]

def kernel (hc : ∀ i j, Commute (T i) (T j)) (v : Fin e → V) : Kernel A m e where
  carrier := {f | read T hc v f = 0}
  zero_mem' := map_zero _
  add_mem' {f g} hf hg := (map_add (read T hc v) f g).trans (by rw [hf,hg,zero_add])
  smul_mem' r f hf := (read_smul T hc v r f).trans (by rw [hf,map_zero])

theorem mem_kernel (f : Free A m e) :
    f ∈ kernel T hc v ↔ read T hc v f = 0 := Iff.rfl

end Representation

end HilbertQuarter.PolyModule
