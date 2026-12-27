import Commuting
namespace HilbertQuarter.QuotientChart
open Dimension Monomial Jets Relations Chart PolynomialMap Transfer MatrixChart
variable {m e : Nat} {K : Type} [Lean.Grind.Field K]
variable (L : Frame m e)
abbrev Poly (K : Type) (m e : Nat) := List (K × Term m e)
def unitTerm (t : Term m e) : Poly K m e := [(1,t)]
def rep (v : Col L → K) : Poly K m e := L.basis.map fun s => (v s,s.val)

/-- A linear quotient in monomial basis coordinates. Stability of its
congruence under each variable gives the polynomial module structure. -/
structure Valid (p : Bool) (Q : Poly K m e → Col L → K) : Prop where
  empty : ∀ c, Q [] c = 0
  linear : ∀ a t x c, Q ((a,t)::x) c = a * Q (unitTerm t) c + Q x c
  stable : ∀ i x y, Q x = Q y → Q (shift L i x) = Q (shift L i y)
  basis : ∀ a : Col L, Q (unitTerm a.val) = delta L a
  support : p = true → ∃ cap, ∀ t : Term m e, cap < deg t.1 → ∀ c, Q (unitTerm t) c = 0

abbrev Point (K : Type) [Lean.Grind.Field K] (p : Bool) :=
  {Q : Poly K m e → Col L → K // Valid L p Q}
variable (f : Entry L → K)
theorem eval_rep (un : L.basis.Nodup) (all : ∀ s, s ∈ L.basis) (v : Col L → K) :
    value L f (rep L v) = v := by
  funext c
  refine Eq.trans ?_ (lookup L f c v _ un (all c))
  unfold value rep
  rw [List.map_map]
  congr 2
  funext s
  change v s * nf L f s.val c = nf L f c.val s * v s
  unfold nf
  rw [dite_eq_left s.property,dite_eq_left c.property]
  split <;> split <;> grind

theorem eval_unit (t : Term m e) : value L f (unitTerm t) = nf L f t := by
  funext c
  change 1*nf L f t c + 0 = _
  grind

theorem valid {p} (ok : locus L p f) (un : L.basis.Nodup) (all : ∀ s, s ∈ L.basis) :
    Valid L p (value L f) where
  empty c := rfl
  linear a t x c := by rw [eval_unit]; rfl
  stable i x y h := by
    funext c
    rw [transform L f ok.1 un all, transform L f ok.1 un all,h]
  basis a := by
    rw [eval_unit]
    funext c
    unfold nf delta
    rw [dite_eq_left a.property]
    split <;> split <;> grind
  support hp := by
    obtain ⟨cap,h⟩ := ok.2 hp
    exact ⟨cap,fun t ht => by rw [eval_unit]; exact h t ht⟩

variable {p : Bool} (Q : Point L K p)
def coeff (r : Entry L) := Q.val (unitTerm r.1.val) r.2
theorem normal (t : Term m e) : nf L (coeff L Q) t = Q.val (unitTerm t) := by
  classical
  funext c
  unfold nf
  split
  next h =>
    rw [Q.property.basis ⟨t,h⟩]
    unfold delta
    split <;> split <;> grind
  next => rfl

theorem recover : value L (coeff L Q) = Q.val := by
  funext x c
  induction x with
  | nil => exact (Q.property.empty c).symm
  | cons a x ih =>
    change a.1 * nf L (coeff L Q) a.2 c + value L (coeff L Q) x c = _
    rw [ih,normal,Q.property.linear]

theorem section_rep (un : L.basis.Nodup) (all : ∀ s, s ∈ L.basis) (v : Col L → K) :
    Q.val (rep L v) = v := by rw [← recover L Q,eval_rep L _ un all]

theorem equations_of_quotient (un : L.basis.Nodup) (all : ∀ s, s ∈ L.basis) :
    locus L p (coeff L Q) := by
  constructor
  · intro r i c
    have h := Q.property.stable i (unitTerm r.val) (rep L (Q.val (unitTerm r.val)))
      (section_rep L Q un all _).symm
    rw [← recover L Q] at h
    rw [eval_unit] at h
    change value L _ (unitTerm (L.step i r.val)) = _ at h
    rw [eval_unit] at h
    rw [h]
    simp only [value,shift,rep,List.map_map,normal,coeff]
    rfl
  · intro hp
    obtain ⟨cap,h⟩ := Q.property.support hp
    exact ⟨cap,fun t ht => by rw [normal]; exact h t ht⟩
end HilbertQuarter.QuotientChart
