import PrimaryJetWords

/-! # Spreading the word columns of a free primary jet -/

noncomputable section
open scoped Classical

namespace HilbertQuarter.PrimaryCertificate
open Matrix MvPolynomial AlgebraicSpread BasicOpenColumns

variable {R Q G U I C V E J B : Type} [CommRing R] [IsDomain R] [qField : Field Q] [rqAlg : Algebra R Q]
    [rqFrac : IsFractionRing R Q] [Field G] [qgAlg : Algebra Q G] [Algebra R G]
    [rqg : IsScalarTower R Q G] [qg : Algebra.IsAlgebraic Q G]
    [Finite U] [Fintype I] [Fintype C] [Fintype V] [Fintype J] [Fintype B]

include qField rqAlg rqFrac qgAlg rqg qg in
/-- A finite list of words applied to fixed proposed free generators
remains independent in the primary jet on a dense basic open, together
with all polynomial identities of the marked block. -/
theorem primary_word_columns_on_basicOpen
    (x : U → G) (T : I → Matrix C C (MvPolynomial U R))
    (u : E → C → MvPolynomial U R) (v : E → V → MvPolynomial U R)
    (D : Split I C V (MvPolynomial U R)) (d : ℕ) (w : B → List I)
    (g : J → V → MvPolynomial U R)
    (hs : IsPrimary (fun i => (T i).map (eval₂Hom (algebraMap R G) x))
      (evalFamily (algebraMap R G) x u) (evalFamily (algebraMap R G) x v)
      (D.map (eval₂Hom (algebraMap R G) x)))
    (hi : Function.Injective (quotientColumns (depthColumns (D.map (eval₂Hom (algebraMap R G) x)) d)
      (retainedColumns (D.map (eval₂Hom (algebraMap R G) x)) w
        (evalFamily (algebraMap R G) x g)))) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
        let ψ' := (algebraMap F (AlgebraicClosure F)).comp ψ
        ∃ y : U → AlgebraicClosure F,
          (∀ p : MvPolynomial U R, eval₂Hom (algebraMap R G) x p = 0 → eval₂Hom ψ' y p = 0) ∧
          IsPrimary (fun i => (T i).map (eval₂Hom ψ' y))
            (evalFamily ψ' y u) (evalFamily ψ' y v) (D.map (eval₂Hom ψ' y)) ∧
          Function.Injective (quotientColumns (depthColumns (D.map (eval₂Hom ψ' y)) d)
            (retainedColumns (D.map (eval₂Hom ψ' y)) w (evalFamily ψ' y g))) := by
  obtain ⟨r,hr,hd,H⟩ := primary_matrix_on_basicOpen (Q := Q) x T u v D d
    (retainedColumns D w g) hs (by
      simpa only [AlgebraicSpread.evalFamily,retainedColumns_map] using hi)
  refine ⟨r,hr,hd,fun F _ ψ hr' => ?_⟩
  obtain ⟨y,hy,hs',hg⟩ := H F ψ hr'
  refine ⟨y,hy,hs',?_⟩
  simpa only [AlgebraicSpread.evalFamily,retainedColumns_map] using hg

omit [Fintype I] [Fintype C] [Fintype V] in
private theorem split_map_map {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']
    (D : Split I C V A) (f : A →+* A') (g : A' →+* A'') :
    (D.map f).map g = D.map (g.comp f) := by
  cases D
  rfl

private theorem matrix_map_map {X Y A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']
    (M : Matrix X Y A) (f : A →+* A') (g : A' →+* A'') :
    (M.map f).map g = M.map (g.comp f) := rfl

private theorem family_map_map {X Y A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']
    (u : X → Y → A) (f : A →+* A') (g : A' →+* A'') :
    mapFamily g (mapFamily f u) = mapFamily (g.comp f) u := rfl

include qField rqAlg rqFrac qgAlg rqg qg in
/-- The proposed free generators may have arbitrary algebraic entries
at the geometric generic point. Their coordinates can be included
among the finite witness variables and spread on the same open. -/
theorem primary_words_with_generators_on_basicOpen
    (x : U → G) (T : I → Matrix C C (MvPolynomial U R))
    (u : E → C → MvPolynomial U R) (v : E → V → MvPolynomial U R)
    (D : Split I C V (MvPolynomial U R)) (d : ℕ) (w : B → List I) (g : J → V → G)
    (hs : IsPrimary (fun i => (T i).map (eval₂Hom (algebraMap R G) x))
      (evalFamily (algebraMap R G) x u) (evalFamily (algebraMap R G) x v)
      (D.map (eval₂Hom (algebraMap R G) x)))
    (hi : Function.Injective (quotientColumns (depthColumns (D.map (eval₂Hom (algebraMap R G) x)) d)
      (retainedColumns (D.map (eval₂Hom (algebraMap R G) x)) w g))) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] (ψ : R →+* F), ψ r ≠ 0 →
        let ψ' := (algebraMap F (AlgebraicClosure F)).comp ψ
        ∃ (y : U → AlgebraicClosure F) (z : J → V → AlgebraicClosure F),
          (∀ p : MvPolynomial U R, eval₂Hom (algebraMap R G) x p = 0 → eval₂Hom ψ' y p = 0) ∧
          IsPrimary (fun i => (T i).map (eval₂Hom ψ' y))
            (evalFamily ψ' y u) (evalFamily ψ' y v) (D.map (eval₂Hom ψ' y)) ∧
          Function.Injective (quotientColumns (depthColumns (D.map (eval₂Hom ψ' y)) d)
            (retainedColumns (D.map (eval₂Hom ψ' y)) w z)) := by
  let U' := U ⊕ (J × V)
  let x' : U' → G := Sum.elim x (fun p => g p.1 p.2)
  let k : MvPolynomial U R →+* MvPolynomial U' R := (rename Sum.inl).toRingHom
  let g' (j : J) (c : V) : MvPolynomial U' R := X (.inr (j,c))
  have he {A : Type} [CommRing A] (f : R →+* A) (a : U' → A) :
      (eval₂Hom f a).comp k = eval₂Hom f (a ∘ Sum.inl) :=
    RingHom.ext fun p => by
      change eval₂Hom f a (rename Sum.inl p) = _
      rw [eval₂Hom_rename]
  have h₀ : x' ∘ Sum.inl = x := rfl
  have hg₀ : evalFamily (algebraMap R G) x' g' = g := by
    funext j c
    exact eval₂Hom_X' _ _ _
  obtain ⟨r,hr,hd,H⟩ := primary_word_columns_on_basicOpen (Q := Q) x'
    (fun i => (T i).map k) (mapFamily k u) (mapFamily k v) (D.map k) d w g' (by
      simpa only [AlgebraicSpread.evalFamily,family_map_map,matrix_map_map,split_map_map,he,h₀] using hs) (by rwa [split_map_map,he,h₀,hg₀])
  refine ⟨r,hr,hd,fun F _ ψ hr' => ?_⟩
  obtain ⟨a,ha,hA,hI⟩ := H F ψ hr'
  let ψ' := (algebraMap F (AlgebraicClosure F)).comp ψ
  refine ⟨a ∘ Sum.inl,evalFamily ψ' a g',?_,?_,?_⟩
  · intro p hp
    have h := ha (k p) (by
      rw [← RingHom.comp_apply,he,h₀]
      exact hp)
    rwa [← RingHom.comp_apply,he] at h
  · simpa only [AlgebraicSpread.evalFamily,family_map_map,matrix_map_map,split_map_map,he] using hA
  · have hD : (D.map k).map (eval₂Hom ψ' a) = D.map (eval₂Hom ψ' (a ∘ Sum.inl)) := by
      rw [split_map_map,he]
    rw [← hD]
    exact hI

end HilbertQuarter.PrimaryCertificate
