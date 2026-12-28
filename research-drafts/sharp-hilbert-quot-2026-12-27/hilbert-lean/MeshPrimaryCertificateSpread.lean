import MeshPolynomialSpread
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Dense-open spreading of an exact primary matrix certificate -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.PrimaryCertificate
open Matrix MvPolynomial AlgebraicSpread BasicOpenColumns

variable {I C V E : Type} [Fintype I] [Fintype C] [Fintype V]

/-- A primary block in arbitrary ambient coordinate dimension. The matrices
on the block are centered at the recorded support. -/
structure Split (I C V : Type) (A : Type) where
  atPoint : I → A
  centered : I → Matrix V V A
  embed : Matrix C V A
  retract : Matrix V C A
  complementRows : I → Matrix C C A

variable {A B : Type} [CommRing A] [CommRing B]

def Split.map (f : A →+* B) (D : Split I C V A) : Split I C V B :=
  ⟨f ∘ D.atPoint,fun i => (D.centered i).map f,D.embed.map f,D.retract.map f,
    fun i => (D.complementRows i).map f⟩

def centeredAmbient (T : I → Matrix C C A) (D : Split I C V A) (i : I) : Matrix C C A :=
  T i - D.atPoint i • 1

/-- The last identity certifies that the split summand is the entire
joint generalized eigenspace, and remains so on specialization. -/
structure IsPrimary (T : I → Matrix C C A) (u : E → C → A) (v : E → V → A)
    (D : Split I C V A) : Prop where
  retraction : D.retract * D.embed = 1
  embed_action : ∀ i, centeredAmbient T D i * D.embed = D.embed * D.centered i
  retract_action : ∀ i, D.retract * centeredAmbient T D i = D.centered i * D.retract
  generators : ∀ e, D.retract *ᵥ u e = v e
  nilpotent : ∀ i, D.centered i ^ Fintype.card C = 0
  complement : (∑ i, D.complementRows i * centeredAmbient T D i ^ Fintype.card C) =
    1 - D.embed * D.retract

omit [Fintype I] [Fintype C] [Fintype V] in
private theorem map_centeredAmbient (f : A →+* B) (T : I → Matrix C C A) (D : Split I C V A) (i : I) :
    (centeredAmbient T D i).map f = centeredAmbient (fun i => (T i).map f) (D.map f) i := by
  ext a b
  by_cases h : a = b <;> simp [centeredAmbient,Split.map,h]

private theorem matrix_one_map {N : Type} [Fintype N] (f : A →+* B) :
    (1 : Matrix N N A).map f = 1 :=
  map_one (f.mapMatrix : Matrix N N A →+* Matrix N N B)

private theorem matrix_zero_map {N : Type} [Fintype N] (f : A →+* B) :
    (0 : Matrix N N A).map f = 0 :=
  map_zero (f.mapMatrix : Matrix N N A →+* Matrix N N B)

private theorem matrix_sub_map {N : Type} [Fintype N] (f : A →+* B) (P Q : Matrix N N A) :
    (P-Q).map f = P.map f - Q.map f :=
  map_sub (f.mapMatrix : Matrix N N A →+* Matrix N N B) P Q

private theorem matrix_sum_map {N H : Type} [Fintype N] [Fintype H] (f : A →+* B)
    (P : H → Matrix N N A) : (∑ i, P i).map f = ∑ i, (P i).map f :=
  map_sum (f.mapMatrix : Matrix N N A →+* Matrix N N B) P Finset.univ

theorem IsPrimary.specialize {R : Type} [CommRing R]
    (f : R →+* A) (g : R →+* B) (hfg : ∀ a b, f a = f b → g a = g b)
    (T : I → Matrix C C R) (u : E → C → R) (v : E → V → R) (D : Split I C V R)
    (h : IsPrimary (fun i => (T i).map f) (mapFamily f u) (mapFamily f v) (D.map f)) :
    IsPrimary (fun i => (T i).map g) (mapFamily g u) (mapFamily g v) (D.map g) := by
  have hs {X Y : Type} {M N : Matrix X Y R} (h : M.map f = N.map f) :
      M.map g = N.map g :=
    Matrix.ext fun a b => hfg _ _ (congrFun (congrFun h a) b)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have he : (D.retract * D.embed).map g = (1 : Matrix V V R).map g := hs (by
      simpa only [Matrix.map_mul,matrix_one_map,Split.map] using h.retraction)
    simpa only [Split.map,Matrix.map_mul,matrix_one_map] using he
  · intro i
    have he : (centeredAmbient T D i * D.embed).map g = (D.embed * D.centered i).map g := hs (by
      simpa only [Matrix.map_mul,map_centeredAmbient,Split.map] using h.embed_action i)
    simpa only [Matrix.map_mul,map_centeredAmbient,Split.map] using he
  · intro i
    have he : (D.retract * centeredAmbient T D i).map g = (D.centered i * D.retract).map g := hs (by
      simpa only [Matrix.map_mul,map_centeredAmbient,Split.map] using h.retract_action i)
    simpa only [Matrix.map_mul,map_centeredAmbient,Split.map] using he
  · intro k
    have he (j : V) : g ((D.retract *ᵥ u k) j) = g (v k j) := hfg _ _ (by
      rw [RingHom.map_mulVec]
      exact congrFun (h.generators k) j)
    funext j
    have hj := he j
    rw [RingHom.map_mulVec] at hj
    exact hj
  · intro i
    have he : (D.centered i ^ Fintype.card C).map g = (0 : Matrix V V R).map g := hs (by
      simpa only [Matrix.map_pow,matrix_zero_map,Split.map] using h.nilpotent i)
    simpa only [Matrix.map_pow,matrix_zero_map,Split.map] using he
  · have he : (∑ i, D.complementRows i * centeredAmbient T D i ^ Fintype.card C).map g =
        (1 - D.embed * D.retract).map g := hs (by
        simpa only [matrix_sum_map,Matrix.map_mul,Matrix.map_pow,map_centeredAmbient,
          matrix_sub_map,matrix_one_map,Split.map] using h.complement)
    simpa only [matrix_sum_map,Matrix.map_mul,Matrix.map_pow,map_centeredAmbient,
      matrix_sub_map,matrix_one_map,Split.map] using he

omit [Fintype I] in
private theorem embed_pow (T : I → Matrix C C A) (D : Split I C V A) (i : I)
    (h : centeredAmbient T D i * D.embed = D.embed * D.centered i) (d : ℕ) :
    centeredAmbient T D i ^ d * D.embed = D.embed * D.centered i ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

/-- The image equals the intersection of the kernels of the shifted
operators to the ambient dimension. Over a field this is the joint
generalized eigenspace at the specified support. -/
theorem IsPrimary.range_eq (T : I → Matrix C C A) (u : E → C → A) (v : E → V → A)
    (D : Split I C V A) (h : IsPrimary T u v D) :
    Set.range D.embed.mulVec =
      {a : C → A | ∀ i, (centeredAmbient T D i ^ Fintype.card C) *ᵥ a = 0} := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩ i
    rw [Matrix.mulVec_mulVec,embed_pow T D i (h.embed_action i),h.nilpotent i,Matrix.mul_zero,
      Matrix.zero_mulVec]
  · intro ha
    refine ⟨D.retract *ᵥ a,?_⟩
    rw [Matrix.mulVec_mulVec]
    have hz : (∑ i, D.complementRows i * centeredAmbient T D i ^ Fintype.card C) *ᵥ a = 0 := by
      rw [Matrix.sum_mulVec]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Matrix.mulVec_mulVec,ha i,Matrix.mulVec_zero]
    rw [h.complement,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at hz
    exact hz.symm

def wordProduct (T : I → Matrix V V A) : List I → Matrix V V A
  | [] => 1
  | i :: w => T i * wordProduct T w

/-- The depth tail columns are the products of exactly `d` shifted
coordinates applied to each basis vector of the primary block. -/
def depthColumns (D : Split I C V A) (d : ℕ) :
    ({w : List I // w.length = d} × V) → V → A :=
  fun (w,c) j => wordProduct D.centered w.val j c

omit [Fintype I] [Fintype C] in
theorem wordProduct_map (f : A →+* B) (D : Split I C V A) (w : List I) :
    (wordProduct D.centered w).map f = wordProduct (D.map f).centered w := by
  induction w with
  | nil => exact matrix_one_map (N := V) f
  | cons i w ih => simp only [wordProduct,Matrix.map_mul,ih,Split.map]

omit [Fintype I] [Fintype C] in
theorem depthColumns_map (f : A →+* B) (D : Split I C V A) (d : ℕ) :
    mapFamily f (depthColumns D d) = depthColumns (D.map f) d := by
  funext a j
  exact congrFun (congrFun (wordProduct_map f D a.1.val) j) a.2

section Spread

variable {R Q G U J : Type} [CommRing R] [IsDomain R] [qField : Field Q] [rqAlg : Algebra R Q]
    [rqFrac : IsFractionRing R Q] [Field G] [qgAlg : Algebra Q G] [Algebra R G]
    [rqg : IsScalarTower R Q G] [qg : Algebra.IsAlgebraic Q G] [Finite U] [Fintype J]

include qField rqAlg rqFrac qgAlg rqg qg in
/-- A single open preserves the full primary splitting, the marked support
coordinates and generator relations, and injectivity of chosen polynomial
columns in the depth jet. Ambient and primary dimensions are independent. -/
theorem primary_matrix_on_basicOpen
    (x : U → G) (T : I → Matrix C C (MvPolynomial U R))
    (u : E → C → MvPolynomial U R) (v : E → V → MvPolynomial U R)
    (D : Split I C V (MvPolynomial U R)) (d : ℕ) (kept : J → V → MvPolynomial U R)
    (hs : IsPrimary (fun i => (T i).map (eval₂Hom (algebraMap R G) x))
      (evalFamily (algebraMap R G) x u) (evalFamily (algebraMap R G) x v)
      (D.map (eval₂Hom (algebraMap R G) x)))
    (hi : Function.Injective (quotientColumns (depthColumns (D.map (eval₂Hom (algebraMap R G) x)) d)
      (evalFamily (algebraMap R G) x kept))) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
        let ψ' := (algebraMap F (AlgebraicClosure F)).comp ψ
        ∃ y : U → AlgebraicClosure F,
          (∀ p : MvPolynomial U R, eval₂Hom (algebraMap R G) x p = 0 → eval₂Hom ψ' y p = 0) ∧
          IsPrimary (fun i => (T i).map (eval₂Hom ψ' y))
            (evalFamily ψ' y u) (evalFamily ψ' y v) (D.map (eval₂Hom ψ' y)) ∧
          Function.Injective (quotientColumns (depthColumns (D.map (eval₂Hom ψ' y)) d)
            (evalFamily ψ' y kept)) := by
  obtain ⟨r,hr,hd,H⟩ := finite_polynomial_quotientColumns (R := R) (Q := Q)
    x (depthColumns D d) kept (by
      change Function.Injective (quotientColumns (mapFamily (eval₂Hom (algebraMap R G) x)
        (depthColumns D d)) _)
      rw [depthColumns_map]
      exact hi)
  refine ⟨r,hr,hd,?_⟩
  intro F _ ψ hψ
  obtain ⟨y,hy,hI⟩ := H F ψ hψ
  refine ⟨y,hy,?_,?_⟩
  swap
  · rw [← depthColumns_map]
    exact hI
  apply IsPrimary.specialize (eval₂Hom (algebraMap R G) x) _ _ T u v D hs
  intro a b hab
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hy _ (by rw [map_sub,hab,sub_self])

end Spread
end HilbertQuarter.PrimaryCertificate
