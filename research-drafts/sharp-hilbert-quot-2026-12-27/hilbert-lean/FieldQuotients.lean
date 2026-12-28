import SchemeMaps

/-!
# Field-valued points of the glued scheme
-/
noncomputable section
namespace HilbertQuarter.QuotScheme
open AlgebraicGeometry CategoryTheory
open Overlap AffineTest Coverage PolyModule

variable (K : Type) [Field K] {m e n : ℕ} (p : Bool) (F : Type) [Field F] [Algebra K F]

abbrev Points (m e n : ℕ) :=
  {a : affine F ⟶ scheme K p m e n // a ≫ base K p m e n = spec (algebraMap K F)}

theorem factor (a : Points K p F m e n) :
    ∃ (i : Index m e n) (f : R i K p →ₐ[K] F), realize K p i f = a.val := by
  obtain ⟨i,y,hy⟩ := covered K p (a.val (default : affine F))
  have hs : Set.range a.val ⊆ Set.range (ι K p i) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨y,hy.trans (congrArg a.val (Subsingleton.elim _ x))⟩
  let z := IsOpenImmersion.lift (ι K p i) a.val hs
  have hz : z ≫ ι K p i = a.val := IsOpenImmersion.lift_fac _ _ hs
  have ho : z ≫ Spec.algebraMap K (R i K p) = Spec.algebraMap K F := by
    change z ≫ basePatch K p i = spec (algebraMap K F)
    rw [← patch_base,← Category.assoc,hz,a.property]
  obtain ⟨f,hf⟩ := (Spec.homEquivAlgHom (R := K) (A := R i K p) (B := F)).symm.surjective
    ⟨z,ho⟩
  have he : spec f.toRingHom = z := congrArg Subtype.val hf
  exact ⟨i,f,by rw [realize,he,hz]⟩

theorem classify (a : Points K p F m e n) :
    ∃! N : Kernel F m e, QuotPoint n p N ∧
      ∃ (i : Index m e n) (f : R i K p →ₐ[K] F), obj i f = N ∧ realize K p i f = a.val := by
  obtain ⟨i,f,hf⟩ := factor K p F a
  refine ⟨obj i f,⟨fromChart _ i.h (QuotFunctor.represents i.L K F i.h p f).property,
    i,f,rfl,hf⟩,?_⟩
  rintro _ ⟨_,j,g,rfl,hg⟩
  exact (realize_eq K p j i g f).mp (hg.trans hf.symm)

def fieldPoint (a : Points K p F m e n) : {N : Kernel F m e // QuotPoint n p N} :=
  ⟨(classify K p F a).exists.choose,(classify K p F a).exists.choose_spec.1⟩

theorem fieldPoint_eq (a : Points K p F m e n) (i : Index m e n)
    (f : R i K p →ₐ[K] F) (hf : realize K p i f = a.val) :
    (fieldPoint K p F a).val = obj i f := by
  obtain ⟨j,g,hg,ha⟩ := (classify K p F a).exists.choose_spec.2
  exact hg.symm.trans ((realize_eq K p j i g f).mp (ha.trans hf.symm))

/-- Over any extension field the scheme has exactly the polynomial
submodules with quotient dimension n, with the nth power imposed at zero
in the truncated case. -/
def fieldEquiv (m e n : ℕ) :
    Points K p F m e n ≃ {N : Kernel F m e // QuotPoint n p N} := by
  apply Equiv.ofBijective (fieldPoint K p F)
  constructor
  · intro a b h
    obtain ⟨i,f,hf⟩ := factor K p F a
    obtain ⟨j,g,hg⟩ := factor K p F b
    apply Subtype.ext
    rw [← hf,← hg,realize_eq,← fieldPoint_eq K p F a i f hf,
      ← fieldPoint_eq K p F b j g hg,h]
  · rintro ⟨N,hN⟩
    obtain ⟨L,v,_,f,hf⟩ := (covered_iff N K).mp hN
    let i : Index m e n := ⟨L,v⟩
    let a : Points K p F m e n := ⟨realize K p i f,realize_base K p i f⟩
    exact ⟨a,Subtype.ext ((fieldPoint_eq K p F a i f rfl).trans hf)⟩

end HilbertQuarter.QuotScheme
