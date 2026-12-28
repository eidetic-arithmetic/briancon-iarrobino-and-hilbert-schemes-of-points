import QuotFunctor

/-!
# A finite presentation of the universal kernel

Generator expressions and one-variable multiples of the chosen basis
generate the whole kernel.  This works over nonfields and also when the
basis of terms is not a staircase.
-/
noncomputable section
namespace HilbertQuarter.Border
open Monomial MatrixChart Jets ChartRing ChartPoints PolyModule QuotFunctor MvPolynomial

variable {m e n : ℕ} {p : Bool} {A : Type*} [CommRing A] (L : Frame m e) [Finite (Col L)]

abbrev Row := Fin e ⊕ (Var m × Col L)

def input (A : Type*) [CommRing A] : Row L → Free A m e
  | .inl j => gen A m e j
  | .inr (i,a) => (X i : Pol A m) • term A a.val

def rel (x : Cell L → A) (r : Row L) :=
  input L A r - sectionMap L A (fun c => x (r,c))

def moduleOf (x : Cell L → A) :=
  Submodule.span (Pol A m) (Set.range (rel L x))

variable (x : Cell L → A)

theorem row_eq (r : Row L) :
    projection (moduleOf L x) (input L A r) =
      basisMap L (moduleOf L x) (fun c => x (r,c)) := by
  rw [basisMap,LinearMap.comp_apply,← sub_eq_zero,← map_sub,projection_zero]
  exact Submodule.subset_span ⟨r,rfl⟩

theorem equivariant (i : Var m) (u : Space L A) :
    (X i : Pol A m) • basisMap L (moduleOf L x) u =
      basisMap L (moduleOf L x) (ops L x i u) := by
  let N := moduleOf L x
  let T : Module.End A (Target N) := Algebra.lsmul A A (Target N) (X i : Pol A m)
  have eq : T.comp (basisMap L N) = (basisMap L N).comp (ops L x i) := by
    apply (basis L A).ext
    intro a
    rw [LinearMap.comp_apply,LinearMap.comp_apply,basisMap_basis,on_basis]
    exact (projection_smul N _ _).symm.trans (row_eq L x (.inr (i,a)))
  exact LinearMap.congr_fun eq u

theorem reduce (h : Normal L n p (ops L x) (generators L x)) (f : Free A m e) :
    projection (moduleOf L x) f =
      basisMap L (moduleOf L x) (PolyModule.read _ h.1 (generators L x) f) := by
  have aux (j : Fin e) (r : Pol A m) :
      projection (moduleOf L x) (r • gen A m e j) =
        basisMap L (moduleOf L x)
          (PolyModule.read _ h.1 (generators L x) (r • gen A m e j)) := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq,algebraMap_smul,map_smul,map_smul,map_smul,read_gen]
      exact congrArg (a • ·) (row_eq L x (.inl j))
    | add f g hf hg =>
      rw [add_smul,map_add,map_add,map_add,hf,hg]
    | mul_X r i hr =>
      rw [mul_comm,mul_smul,projection_smul,hr,equivariant,read_smul _ _ _ (X i),rep_X]
  have eq : ∑ j, f j • gen A m e j = f := (gen A m e).sum_repr f
  rw [← eq,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j _ => aux j _

theorem presentation (h : Normal L n p (ops L x) (generators L x)) :
    kernel _ h.1 (generators L x) = moduleOf L x := by
  apply le_antisymm
  · intro f hf
    rw [← projection_zero,reduce L x h, (mem_kernel _ _ _ _).mp hf, map_zero]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j|⟨i,a⟩,rfl⟩
    · apply (mem_kernel _ _ _ _).mpr
      rw [rel,map_sub,QuotFunctor.split _ _ _ h,input,read_gen]
      exact sub_self _
    · apply (mem_kernel _ _ _ _).mpr
      rw [rel,map_sub,QuotFunctor.split _ _ _ h,input,read_smul,rep_X,
        term,read_vector,h.2.1,on_basis,sub_self]

end HilbertQuarter.Border
