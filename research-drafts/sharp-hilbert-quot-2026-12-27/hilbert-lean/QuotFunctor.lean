import PolyModule

/-!
# Quotients on a chosen monomial basis

The parameter over A is an actual submodule of A[z₁,…,zᵣ]^e.  The images
of the chosen terms must be a basis of the quotient over A.  The coordinate
homomorphism is uniquely determined by that kernel, in either chart.
-/

noncomputable section
namespace HilbertQuarter.QuotFunctor
open Monomial MatrixChart Jets ChartRing ChartPoints PolyModule MvPolynomial

variable {m e n : ℕ} {p : Bool} {A : Type*} [CommRing A] (L : Frame m e) [Finite (Col L)]

def sectionMap (A : Type*) [CommRing A] : Space L A →ₗ[A] Free A m e :=
  (basis L A).constr A (fun a => term A a.val)

@[simp] theorem sectionMap_basis (a : Col L) :
    sectionMap L A (basis L A a) = term A a.val :=
  Module.Basis.constr_basis _ _ _ _

abbrev Target (N : Kernel A m e) := Free A m e ⧸ N

def projection (N : Kernel A m e) : Free A m e →ₗ[A] Target N :=
  N.mkQ.restrictScalars A

theorem projection_zero (N : Kernel A m e) (f : Free A m e) :
    projection N f = 0 ↔ f ∈ N := Submodule.Quotient.mk_eq_zero N

theorem projection_smul (N : Kernel A m e) (r : Pol A m) (f : Free A m e) :
    projection N (r • f) = r • projection N f :=
  N.mkQ.map_smul r f

def basisMap (N : Kernel A m e) : Space L A →ₗ[A] Target N :=
  (projection N).comp (sectionMap L A)

@[simp] theorem basisMap_basis (N : Kernel A m e) (a : Col L) :
    basisMap L N (basis L A a) = projection N (term A a.val) := by
  simp [basisMap]

def InChart (n : ℕ) (p : Bool) (N : Kernel A m e) : Prop :=
  Function.Bijective (basisMap L N) ∧ (p = true → power A m e n ≤ N)

section ToKernel
variable (T : Var m → Module.End A (Space L A)) (v : Fin e → Space L A)
    (h : Normal L n p T v)

theorem split (h : Normal L n p T v) (u : Space L A) :
    PolyModule.read T h.1 v (sectionMap L A u) = u := by
  have eq : (PolyModule.read T h.1 v).comp (sectionMap L A) = LinearMap.id := by
    apply (basis L A).ext
    intro a
    rw [LinearMap.comp_apply,sectionMap_basis,term,read_vector,h.2.1,LinearMap.id_apply]
  exact LinearMap.congr_fun eq u

theorem modulo (h : Normal L n p T v) (f : Free A m e) :
    basisMap L (kernel T h.1 v) (PolyModule.read T h.1 v f) =
      projection (kernel T h.1 v) f := by
  change projection _ _ = _
  rw [← sub_eq_zero,← map_sub,projection_zero,mem_kernel,map_sub,split L T v h,sub_self]

theorem valid (h : Normal L n p T v) : InChart L n p (kernel T h.1 v) := by
  constructor
  · constructor
    · intro u w he
      change projection _ _ = projection _ _ at he
      rw [← sub_eq_zero,← map_sub,projection_zero,mem_kernel,map_sub,
        split L T v h,split L T v h,sub_eq_zero] at he
      exact he
    · intro q
      obtain ⟨f,rfl⟩ := (kernel T h.1 v).mkQ_surjective q
      exact ⟨_,modulo L T v h f⟩
  · intro hp
    rw [power_le]
    intro j w hw
    rw [mem_kernel,read_vector,h.2.2 hp j w hw]

end ToKernel

def Matrices (A : Type*) [CommRing A] (n : ℕ) (p : Bool) :=
  {x : Cell L → A // Normal L n p (ops L x) (generators L x)}

def Kernels (A : Type*) [CommRing A] (n : ℕ) (p : Bool) :=
  {N : Kernel A m e // InChart L n p N}

def toKernel (x : Matrices L A n p) : Kernels L A n p :=
  ⟨kernel _ x.property.1 _,valid L _ _ x.property⟩

theorem toKernel_injective :
    Function.Injective (toKernel L (A := A) (n := n) (p := p)) := by
  intro x y he
  have heq : kernel _ x.property.1 (generators L x.val) =
      kernel _ y.property.1 (generators L y.val) := congrArg Subtype.val he
  have re (f : Free A m e) :
      PolyModule.read _ x.property.1 (generators L x.val) f =
      PolyModule.read _ y.property.1 (generators L y.val) f := by
    have hy := modulo L _ _ y.property f
    have hx := modulo L _ _ x.property f
    rw [heq] at hx
    exact (valid L _ _ y.property).1.1 (hx.trans hy.symm)
  apply Subtype.ext
  funext z
  rcases z with ⟨j|⟨i,a⟩,c⟩
  · have eq := re (gen A m e j)
    rw [read_gen,read_gen] at eq
    exact congrFun eq c
  · have eq := re ((X i : Pol A m) • term A a.val)
    rw [read_smul,read_smul,rep_X,rep_X,term,read_vector,read_vector,
      x.property.2.1,y.property.2.1,on_basis,on_basis] at eq
    exact congrFun eq c

section FromKernel
variable (N : Kernel A m e) (hb : Function.Bijective (basisMap L N))

def coord (hb : Function.Bijective (basisMap L N)) : Target N ≃ₗ[A] Space L A :=
  (LinearEquiv.ofBijective _ hb).symm

def transport (hb : Function.Bijective (basisMap L N)) :
    Pol A m →ₐ[A] Module.End A (Space L A) :=
  ((coord L N hb).conjAlgEquiv A).toAlgHom.comp (Algebra.lsmul A A (Target N))

theorem transport_apply (r : Pol A m) (q : Target N) :
    transport L N hb r (coord L N hb q) = coord L N hb (r • q) := by
  change coord L N hb (r • (coord L N hb).symm (coord L N hb q)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem toKernel_surjective :
    Function.Surjective (toKernel L (A := A) (n := n) (p := p)) := by
  rintro ⟨N,hb,hp⟩
  let ρ := transport L N hb
  let T (i : Var m) := ρ (X i)
  let v (j : Fin e) := coord L N hb (projection N (gen A m e j))
  have hc (i j) : Commute (T i) (T j) := (Commute.all (X i) (X j)).map ρ
  have rh : rep T hc = ρ := MvPolynomial.algHom_ext fun i => rep_X _ _ i
  have reads (f : Free A m e) :
      PolyModule.read T hc v f = coord L N hb (projection N f) := by
    have eq : ∑ j, f j • gen A m e j = f := (gen A m e).sum_repr f
    change ∑ j, rep T hc (f j) (v j) = _
    conv_rhs => rw [← eq,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [rh,projection_smul]
    exact transport_apply _ _ _ _ _
  have hm : Normal L n p T v := by
    refine ⟨hc,?_,?_⟩
    · intro a
      rw [← read_vector T hc v,reads]
      change coord L N hb (projection N (term A a.val)) = _
      rw [← basisMap_basis L N a]
      exact (LinearEquiv.ofBijective _ hb).symm_apply_apply _
    · intro h j w hw
      rw [← read_vector T hc v,reads,(projection_zero N _).mpr
        ((power_le n N).mp (hp h) j w hw),map_zero]
  have ht : Normal L n p (ops L (encode L T v)) (generators L (encode L T v)) := by
    rwa [ops_encode,generators_encode]
  refine ⟨⟨encode L T v,ht⟩,?_⟩
  apply Subtype.ext
  change kernel _ ht.1 _ = N
  have ke (T' : Var m → Module.End A (Space L A)) (v' : Fin e → Space L A)
      (h' : Normal L n p T' v') (ht' : T' = T) (hv' : v' = v) : kernel T' h'.1 v' = N := by
    subst T' v'
    ext f
    rw [mem_kernel,reads,LinearEquiv.map_eq_zero_iff,projection_zero]
  exact ke _ _ ht (ops_encode _ _ _) rfl

end FromKernel

/-- Units in change of basis and all commutation equations are included.
The punctual version uses the ideal power over the base algebra itself. -/
def represents (K : Type) [Field K] (A : Type*) [CommRing A] [Algebra K A]
    (h : Valid L n) (p : Bool) :
    (ChartRing.Ring K L n p →ₐ[K] A) ≃ Kernels L A n p :=
  (points K A L h p).trans
    (Equiv.ofBijective (toKernel L) ⟨toKernel_injective L,toKernel_surjective L⟩)

end HilbertQuarter.QuotFunctor
