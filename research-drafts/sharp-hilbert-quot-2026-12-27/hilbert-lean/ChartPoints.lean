import Atlas

/-!
# Points of the chart over a commutative algebra

This works over arbitrary commutative base algebras, including nonreduced
ones.  No identification of a scheme by its closed points is used here.
-/

noncomputable section

namespace HilbertQuarter.ChartPoints
open Monomial MatrixChart Jets Chart ChartRing KrullChart MvPolynomial

variable {K I : Type} [Field K] {A : Type*} [CommRing A]

section Presentation
variable [Algebra K A] (S : Set (MvPolynomial I K))

def entries (f : MvPolynomial I K ⧸ Ideal.span S →ₐ[K] A) (i : I) : A :=
  f (Ideal.Quotient.mkₐ K _ (X i))

theorem from_entries (f : MvPolynomial I K ⧸ Ideal.span S →ₐ[K] A) :
    aeval (entries S f) = f.comp (Ideal.Quotient.mkₐ K _) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [aeval_X]
  rfl

/-- Give the generators and relations of an affine algebra as its functor
of points. The equations are tested only on the specified generators. -/
def presentation :
    (MvPolynomial I K ⧸ Ideal.span S →ₐ[K] A) ≃
      {x : I → A // ∀ g ∈ S, aeval x g = 0} where
  toFun f := ⟨entries S f, by
    intro g hg
    rw [from_entries, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg), map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ _ (aeval x.val) (by
    have h : Ideal.span S ≤ RingHom.ker (aeval x.val) :=
      Ideal.span_le.mpr fun g hg => RingHom.mem_ker.mpr (x.property g hg)
    exact fun _ hg => RingHom.mem_ker.mp (h hg))
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    rw [Ideal.Quotient.liftₐ_comp]
    exact from_entries S f
  right_inv x := by
    apply Subtype.ext
    funext i
    simp only [entries,← AlgHom.comp_apply,Ideal.Quotient.liftₐ_comp,aeval_X]

end Presentation

variable {m e n : ℕ} (L : Frame m e) [Finite (Col L)]

abbrev Space (A : Type*) := Col L → A
abbrev basis (A : Type*) [CommRing A] := Pi.basisFun A (Col L)

def ops (x : Cell L → A) (i : Var m) : Module.End A (Space L A) :=
  (basis L A).constr A (fun b c => x (.inr (i,b),c))

@[simp] theorem on_basis (x : Cell L → A) (i : Var m) (a : Col L) :
    ops L x i (basis L A a) = fun c => x (.inr (i,a),c) :=
  Module.Basis.constr_basis _ _ _ _

def generators (x : Cell L → A) (j : Fin e) : Space L A := fun c => x (.inl j,c)

def encode (T : Var m → Module.End A (Space L A)) (v : Fin e → Space L A) :
    Cell L → A
  | (.inl j, c) => v j c
  | (.inr (i,a), c) => T i (basis L A a) c

@[simp] theorem ops_encode (T : Var m → Module.End A (Space L A)) (v : Fin e → Space L A) :
    ops L (encode L T v) = T := by
  funext i
  apply (basis L A).ext
  intro a
  rw [on_basis]
  rfl

@[simp] theorem generators_encode (T : Var m → Module.End A (Space L A))
    (v : Fin e → Space L A) : generators L (encode L T v) = v := rfl

@[simp] theorem encode_ops (x : Cell L → A) :
    encode L (ops L x) (generators L x) = x := by
  funext c
  rcases c with ⟨j|⟨i,a⟩,c⟩
  · rfl
  · simp [encode]

def applyWord {U V : Type*} [AddCommGroup V] [Module A V]
    (T : U → Module.End A V) (v : V) : List U → V
  | [] => v
  | i :: w => T i (applyWord T v w)

def Normal (n : ℕ) (p : Bool) (T : Var m → Module.End A (Space L A))
    (v : Fin e → Space L A) : Prop :=
  (∀ i j, Commute (T i) (T j)) ∧
  (∀ a : Col L, applyWord T (v a.val.2) (word a.val.1) = basis L A a) ∧
  (p = true → ∀ j w, List.length w = n → applyWord T (v j) w = 0)

section Equations
variable [Algebra K A] (h : Valid L n) (x : Cell L → A)

omit [Finite (Col L)] in
theorem eval_addList (l : List (Col L)) (f : Col L → Form K (Cell L)) :
    aeval x (poly (addList (l.map f))) =
      (l.map fun c => aeval x (poly (f c))).sum := by
  induction l <;> simp_all [addList,poly]

include h in
theorem apply_ops (i : Var m) (u : Space L A) (c : Col L) :
    ops L x i u c = (L.basis.map fun b => u b * x (.inr (i,b),c)).sum := by
  classical
  let _ := colType L h
  have hu : (Finset.univ : Finset (Col L)) = L.basis.toFinset :=
    Finset.ext fun i => by simp [h.all]
  rw [ops,Module.Basis.constr_apply_fintype,Finset.sum_apply,hu,
    List.sum_toFinset _ h.unique]
  simp [basis,Pi.smul_apply]

include h in
theorem eval_product (i j : Var m) (a c : Col L) :
    aeval x (poly (K := K) (composite L i j a c)) =
      ops L x j (ops L x i (basis L A a)) c := by
  rw [composite,eval_addList,on_basis,apply_ops L h]
  simp [poly]

include h in
theorem eval_vec (j : Fin e) (w : List (Var m)) (c : Col L) :
    aeval x (poly (K := K) (vec L j w c)) =
      applyWord (ops L x) (generators L x j) w c := by
  induction w generalizing c with
  | nil => simp [vec,poly,applyWord,generators]
  | cons i w ih =>
    rw [vec,eval_addList,applyWord,apply_ops L h]
    simp only [poly,map_mul,aeval_X,ih]

theorem eval_delta (a c : Col L) :
    algebraMap K A (delta L a c) = basis L A a c := by
  classical
  simp [delta,basis,Pi.single_apply,eq_comm]

include h in
theorem relations_iff (p : Bool) :
    (∀ g ∈ relations K L n p, aeval x g = 0) ↔
      Normal L n p (ops L x) (generators L x) := by
  constructor
  · intro hf
    refine ⟨?_,?_,?_⟩
    · intro i j
      apply (basis L A).ext
      intro a
      funext c
      simpa only [map_sub,eval_product L h,sub_eq_zero,mul_apply_eq_comp] using
        hf _ (Or.inl ⟨j,i,a,c,rfl⟩)
    · intro a
      funext c
      simpa only [map_sub,evalTerm,eval_vec L h,aeval_C,eval_delta,sub_eq_zero] using
        hf _ (Or.inr (Or.inl ⟨a,c,rfl⟩))
    · intro hp j w hw
      funext c
      rw [← eval_vec L h (K := K)]
      exact hf _ (Or.inr (Or.inr ⟨hp,j,w,c,hw,rfl⟩))
  · intro H g hg
    rcases hg with ⟨i,j,a,c,rfl⟩ | ⟨a,c,rfl⟩ | ⟨hp,j,w,c,hw,rfl⟩
    · rw [map_sub,eval_product L h,eval_product L h,sub_eq_zero]
      exact congrFun (LinearMap.congr_fun (H.1 j i).eq (basis L A a)) c
    · rw [map_sub,evalTerm,eval_vec L h,aeval_C,eval_delta,H.2.1,sub_self]
    · rw [eval_vec L h,H.2.2 hp j w hw]
      rfl

variable (K A) in
/-- The functor of points of the quotient of the polynomial ring by the
displayed equations. -/
def points (h : Valid L n) (p : Bool) :
    (ChartRing.Ring K L n p →ₐ[K] A) ≃
      {x : Cell L → A // Normal L n p (ops L x) (generators L x)} :=
  (presentation (relations K L n p)).trans
    (Equiv.subtypeEquivRight fun x => relations_iff L h x p)

end Equations

end HilbertQuarter.ChartPoints
