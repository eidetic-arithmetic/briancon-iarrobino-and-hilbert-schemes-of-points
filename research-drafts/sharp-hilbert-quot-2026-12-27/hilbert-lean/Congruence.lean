import QuotientChart
namespace HilbertQuarter.Congruence
open Monomial Jets Relations Transfer MatrixChart QuotientChart
variable {m e : Nat} {K : Type} [Lean.Grind.Field K]
variable (L : Frame m e)
def test (x : Poly K m e) (g : Term m e → K) := sum (x.map fun v => v.1 * g v.2)
def plus (a : K) (x y : Poly K m e) := (x.map fun v => (a*v.1,v.2)) ++ y

structure IsChart (p : Bool) (R : Poly K m e → Poly K m e → Prop) : Prop where
  ext : ∀ x y, (∀ g, test x g = test y g) → R x y
  sym : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  linear : ∀ a {x y u v}, R x y → R u v → R (plus a x u) (plus a y v)
  stable : ∀ i {x y}, R x y → R (shift L i x) (shift L i y)
  spans : ∀ x, ∃ v, R x (rep L v)
  unique : ∀ v w, R (rep L v) (rep L w) → v = w
  support : p = true → ∃ cap, ∀ t : Term m e, cap < deg t.1 → R (unitTerm t) []

abbrev Space (K : Type) [Lean.Grind.Field K] (p : Bool) :=
  {R : Poly K m e → Poly K m e → Prop // IsChart L p R}

theorem test_plus (a : K) (x y : Poly K m e) (g : Term m e → K) :
    test (plus a x y) g = a * test x g + test y g := by
  induction x with
  | nil => change test y g = a*0+_; grind
  | cons b x ih =>
    change a*b.1*g b.2 + test (plus a x y) g = a*(b.1*g b.2 + test x g) + _
    rw [ih]; grind

theorem test_rep (v : Col L → K) (g : Term m e → K) :
    test (rep L v) g = sum (L.basis.map fun s => v s * g s.val) := by
  unfold test rep
  rw [List.map_map]; rfl

variable {p : Bool} (R : Space L K p)
noncomputable def proj (x : Poly K m e) := Classical.choose (R.property.spans x)
theorem reduced (x : Poly K m e) : R.val x (rep L (proj L R x)) :=
  Classical.choose_spec (R.property.spans x)

theorem eq_iff (x y : Poly K m e) : R.val x y ↔ proj L R x = proj L R y := by
  constructor
  · intro h
    exact R.property.unique _ _ (R.property.trans (R.property.sym (reduced L R x))
      (R.property.trans h (reduced L R y)))
  · intro h
    have a := reduced L R x
    rw [h] at a
    exact R.property.trans a (R.property.sym (reduced L R y))

theorem projection (un : L.basis.Nodup) (all : ∀ s, s ∈ L.basis) :
    Valid L p (proj L R) := by
  have empty : proj L R [] = fun _ => 0 := by
    apply R.property.unique
    refine R.property.trans (R.property.sym (reduced L R [])) (R.property.ext _ _ ?_)
    intro g
    rw [test_rep,zero_sum _ _ (by intro s; grind)]
    rfl
  refine ⟨fun c => congrFun empty c,?_,?_,?_,?_⟩
  · intro a t x c
    suffices proj L R ((a,t)::x) = fun s => a * proj L R (unitTerm t) s + proj L R x s from
      congrFun this c
    apply R.property.unique
    apply R.property.trans (R.property.sym (reduced L R _))
    have h := R.property.linear a (reduced L R (unitTerm t)) (reduced L R x)
    have hx : plus a (unitTerm t) x = (a,t)::x := by
      change (a*1,t)::x = _; grind
    rw [hx] at h
    refine R.property.trans h (R.property.ext _ _ ?_)
    intro g
    rw [test_plus,test_rep,test_rep,test_rep,← lin]
    congr 2
    funext s; grind
  · intro i x y h
    exact (eq_iff L R _ _).mp (R.property.stable i ((eq_iff L R _ _).mpr h))
  · intro a
    apply R.property.unique
    apply R.property.trans (R.property.sym (reduced L R _))
    apply R.property.ext
    intro g
    rw [test_rep]
    let f : Entry L → K := fun _ => 0
    have same : delta L a = nf L f a.val := by
      funext s
      unfold nf delta
      rw [dite_eq_left a.property]
      split <;> split <;> grind
    rw [same,lookup L f a (fun s => g s.val) _ un (all a)]
    change 1*g a.val+0 = _; grind
  · intro hp
    obtain ⟨cap,h⟩ := R.property.support hp
    exact ⟨cap,fun t ht c => congrFun (((eq_iff L R _ _).mp (h t ht)).trans empty) c⟩

variable (un : L.basis.Nodup) (all : ∀ s, s ∈ L.basis)
noncomputable def kernel (f : Entry L → K) (x y : Poly K m e) := value L f x = value L f y
include un all in
theorem kernel_valid (f : Entry L → K) (ok : locus L p f) : IsChart L p (kernel L f) where
  ext x y h := funext fun c => h (fun t => nf L f t c)
  sym h := Eq.symm h
  trans h g := Eq.trans h g
  linear a := by
    intro x y u v h g
    unfold kernel at *
    funext c
    let z := fun t => nf L f t c
    change test (plus a x u) z = test (plus a y v) z
    rw [test_plus,test_plus,show test x z = test y z from congrFun h c,
      show test u z = test v z from congrFun g c]
  stable i := fun h => (valid L f ok un all).stable i _ _ h
  spans x := ⟨_,(eval_rep L f un all (value L f x)).symm⟩
  unique v w h := by
    unfold kernel at h
    rwa [eval_rep L f un all,eval_rep L f un all] at h
  support hp := by
    obtain ⟨cap,h⟩ := ok.2 hp
    refine ⟨cap,fun t ht => ?_⟩
    unfold kernel
    rw [eval_unit]
    exact funext (h t ht)

noncomputable def coords (R : Space L K p) (r : Entry L) := proj L R (unitTerm r.1.val) r.2

include un all in
theorem classify : locus L p (coords L R) ∧ kernel L (coords L R) = R.val := by
  let Q : Point L K p := ⟨_,projection L R un all⟩
  refine ⟨equations_of_quotient L Q un all,?_⟩
  change kernel L (coeff L Q) = _
  unfold kernel
  rw [recover]
  exact funext fun x => funext fun y => propext (eq_iff L R x y).symm

include un all in
theorem back (f : Entry L → K) (ok : locus L p f) :
    coords L (⟨_,kernel_valid L un all f ok⟩ : Space L K p) = f := by
  let S : Space L K p := ⟨_,kernel_valid L un all f ok⟩
  funext r
  have h : value L f (unitTerm r.1.val) = value L f (rep L (proj L S (unitTerm r.1.val))) :=
    reduced L S _
  rw [eval_unit,eval_rep L f un all] at h
  change proj L S (unitTerm r.1.val) r.2 = _
  rw [← h]
  unfold nf
  rw [dite_eq_right r.1.property]
end HilbertQuarter.Congruence
