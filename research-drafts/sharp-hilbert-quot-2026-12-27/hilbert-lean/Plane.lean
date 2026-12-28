import SingleBranch
import ProjectedCross

/-!
# One plane as a list of parametrized branches

A ray represents the actions x = c s^a and u = s^d on length m a.
The extra length m can be chosen independently of both orders.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure Ray (K : Type) [Field K] where
  a : ℕ
  d : ℕ
  m : ℕ
  c : K
  ha : 0 < a
  hd : 0 < d
  cop : Nat.Coprime a d
  hc : c ≠ 0

namespace Ray
variable (i : Ray K)

abbrev len := i.m * i.a
def hit (j : Ray K) := min (i.a*j.d) (i.d*j.a)
def fee := error i.a i.d

def Before (j : Ray K) (h : ℕ) :=
  h + j.m + 1 ≤ i.m ∧ h + i.hit j ≤ j.m ∧
    (i.a*j.d = i.d*j.a → i.c^i.d ≠ j.c^i.d)

def x (F : Type) [Field F] [Algebra K F] := scaled i.len i.a (algebraMap K F i.c)
def u (F : Type) [Field F] := (shift i.len i.d : End F (Str F i.len))

theorem nonzero (F : Type) [Field F] [Algebra K F] : algebraMap K F i.c ≠ 0 := by
  simpa only [map_zero] using (algebraMap K F).injective.ne i.hc

theorem u_eq (F : Type) [Field F] : i.u F = scaled i.len i.d (1 : F) := by
  simp [u,scaled]

theorem commute (F : Type) [Field F] [Algebra K F] : Commute (i.x F) (i.u F) := by
  rw [u_eq]
  exact scaled_comm _ _ _ _ _

theorem x_rat (F : Type) [Field F] [Algebra K F] : Invariant.Rational K (i.x F) :=
  scaled_rat K _ _ _

theorem u_rat (F : Type) [Field F] [Algebra K F] : Invariant.Rational K (i.u F) := by
  rw [u_eq,← map_one (algebraMap K F)]
  exact scaled_rat K _ _ _

theorem ends (F : Type) [Field F] [Algebra K F] {k : ℕ} (h : i.m ≤ k) :
    i.x F ^ k = 0 := nil (Nat.mul_le_mul_right _ h) _

theorem cross_dim {j : Ray K} {h : ℕ} (hp : i.Before j h)
    {A : Submodule F (Str F i.len)} (hx : Fixed (i.x F) A) (hu : Fixed (i.u F) A)
    (hh : ∀ v, (i.x F ^ h) v ∈ A) :
    finrank F (common A (i.x F) (i.u F) (j.x F) (j.u F)) ≤ i.hit j := by
  rw [i.u_eq] at hu ⊢
  rw [j.u_eq]
  refine restricted_cross i.ha j.ha i.hd (i.nonzero F) (j.nonzero F)
    one_ne_zero one_ne_zero ?_ hx hu hh hp.2.1 rfl
  intro he
  simp only [one_pow,mul_one,one_mul,← map_pow]
  exact (algebraMap K F).injective.ne (hp.2.2 he)

end Ray

def Ready (h : ℕ) (P : List (Ray K)) :=
  (∀ i ∈ P, h + 1 ≤ i.m) ∧ P.Pairwise (fun i j => i.Before j h)

theorem ready_cons {h : ℕ} {i : Ray K} {P : List (Ray K)} :
    Ready h (i :: P) ↔ h+1 ≤ i.m ∧ (∀ j ∈ P, i.Before j h) ∧ Ready h P := by
  simp only [Ready,List.forall_mem_cons,List.pairwise_cons]
  tauto

def across (i : Ray K) (P : List (Ray K)) := (P.map i.hit).sum
def planeFee : List (Ray K) → ℕ
  | [] => 0
  | i :: P => i.fee + planeFee P + across i P

def widthSum (P : List (Ray K)) := (P.map Ray.a).sum

def Pts : List (Ray K) → Type
  | [] => Empty
  | i :: P => Fin i.len ⊕ Pts P

@[instance_reducible] def ptsFinite : (P : List (Ray K)) → Fintype (Pts P)
  | [] => inferInstanceAs (Fintype Empty)
  | i :: P =>
    let _ := ptsFinite P
    inferInstanceAs (Fintype (Fin i.len ⊕ Pts P))

@[instance_reducible] def ptsEq : (P : List (Ray K)) → DecidableEq (Pts P)
  | [] => inferInstanceAs (DecidableEq Empty)
  | i :: P =>
    let _ := ptsEq P
    inferInstanceAs (DecidableEq (Fin i.len ⊕ Pts P))

attribute [instance] ptsFinite ptsEq

abbrev Ambient (F : Type) (P : List (Ray K)) := Pts P → F

def primaryAction (F : Type) [Field F] [Algebra K F] :
    (P : List (Ray K)) → End F (Ambient F P)
  | [] => 0
  | i :: P => block (i.x F) (primaryAction F P)

def secondary (F : Type) [Field F] :
    (P : List (Ray K)) → End F (Ambient F P)
  | [] => 0
  | i :: P => block (i.u F) (secondary F P)

end HilbertQuarter.Branch
