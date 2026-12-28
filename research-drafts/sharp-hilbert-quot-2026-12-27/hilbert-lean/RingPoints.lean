import Overlap

/-!
# Allow varying algebra structures on the test ring

This version includes the structural ring map from the ground field in
the point. It can therefore be used directly with Spec and global sections.
-/
noncomputable section
namespace HilbertQuarter.Overlap
open MatrixChart ChartRing PolyModule QuotFunctor MvPolynomial

variable {m e n : ℕ} (i j : Index m e n) {K : Type} [Field K]
    {A B : Type*} [CommRing A] [CommRing B] {p : Bool}

abbrev Value (K A : Type*) [Field K] [CommRing A] (m e : ℕ) :=
  (K →+* A) × Kernel A m e

def image (f : R i K p →+* A) : Value K A m e :=
  (f.comp (algebraMap K _),Border.moduleOf i.L
    (fun c => f (Ideal.Quotient.mk _ (X c))))

theorem image_fst (f : R i K p →+* A) :
    (image i f).1 = f.comp (algebraMap K _) := rfl

theorem image_alg [Algebra K A] (f : R i K p →ₐ[K] A) :
    image i f.toRingHom = (algebraMap K A,obj i f) := by
  apply Prod.ext
  · exact RingHom.ext fun r => f.commutes r
  · exact (Change.kernel_formula i.L i.h p f).symm

theorem image_injective :
    Function.Injective (image i (K := K) (A := A) (p := p)) := by
  intro f g h
  let _ := (image i f).1.toAlgebra
  let F : R i K p →ₐ[K] A := ⟨f,fun _ => rfl⟩
  let G : R i K p →ₐ[K] A := ⟨g,fun a => DFunLike.congr_fun (congrArg Prod.fst h.symm) a⟩
  have h' : image i F.toRingHom = image i G.toRingHom := h
  rw [image_alg,image_alg,Prod.mk.injEq] at h'
  have he : F = G := (represents i.L K A i.h p).injective (Subtype.ext h'.2)
  exact congrArg AlgHom.toRingHom he

theorem image_comp (f : R i K p →+* A) (g : A →+* B) :
    image i (g.comp f) = (g.comp (image i f).1,Change.extend g (image i f).2) := by
  unfold image
  rw [Change.moduleOf_map]
  rfl

theorem overlap_iff (f : R i K p →+* A) :
    IsUnit (f (det i j K p)) ↔ ∃ g : R j K p →+* A, image i f = image j g := by
  let _ := (image i f).1.toAlgebra
  let F : R i K p →ₐ[K] A := ⟨f,fun _ => rfl⟩
  change IsUnit (F _) ↔ _
  rw [exists_point_iff]
  constructor
  · rintro ⟨G,hG⟩
    refine ⟨G.toRingHom,?_⟩
    change image i F.toRingHom = _
    rw [image_alg,image_alg,hG]
  · rintro ⟨g,hg⟩
    let G : R j K p →ₐ[K] A := ⟨g,fun a => DFunLike.congr_fun (congrArg Prod.fst hg.symm) a⟩
    have he : image i F.toRingHom = image j G.toRingHom := hg
    rw [image_alg,image_alg,Prod.mk.injEq] at he
    exact ⟨G,he.2⟩

end HilbertQuarter.Overlap
