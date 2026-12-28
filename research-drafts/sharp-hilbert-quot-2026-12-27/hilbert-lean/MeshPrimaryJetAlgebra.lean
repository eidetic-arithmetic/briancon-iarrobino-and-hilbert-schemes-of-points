import MeshSplitPrimary

/-! # Truncated polynomial actions on the full primary jet -/

noncomputable section
open scoped Classical BigOperators

namespace HilbertQuarter.SplitSpecialization
open Jets Monomial ChartRing ChartPoints MatrixChart MeshSupport Module Box MvPolynomial
attribute [local instance] varType

variable {F : Type} [Field F] [IsAlgClosed F] {m e n : ℕ}
  (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
  (hx : Normal L n false (ops L x) (generators L x))
  (p : Point (ops L x))

private abbrev T := shift (ops L x) hx.1 p
private abbrev gen := projected (ops L x) (generators L x) hx.1 p
private abbrev Tc := shift_commute (ops L x) hx.1 p

abbrev PrimaryJet (d : ℕ) := block (ops L x) p ⧸ primaryTail L hx p d

def primaryJetAction (d : ℕ) (i : Var m) : Module.End F (PrimaryJet L hx p d) :=
  (primaryTail L hx p d).mapQ _ (T L hx p i) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,w,h,rfl⟩
    exact Submodule.subset_span ⟨j,i::w,by simp; omega,rfl⟩)

private theorem primaryJetAction_commute (d : ℕ) (i j : Var m) :
    Commute (primaryJetAction L hx p d i) (primaryJetAction L hx p d j) := by
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := (primaryTail L hx p d).mkQ_surjective z
  change (primaryTail L hx p d).mkQ ((T L hx p i * T L hx p j) a) =
    (primaryTail L hx p d).mkQ ((T L hx p j * T L hx p i) a)
  rw [(Tc L hx p i j).eq]

private abbrev poly (d : ℕ) :=
  PolyModule.rep (primaryJetAction L hx p d) (primaryJetAction_commute L hx p d)

private theorem poly_mkQ (d : ℕ) (f : PolyModule.Pol F m) (a : block (ops L x) p) :
    poly L hx p d f ((primaryTail L hx p d).mkQ a) =
      (primaryTail L hx p d).mkQ (PolyModule.rep (T L hx p) (Tc L hx p) f a) := by
  induction f using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes]
    exact ((primaryTail L hx p d).mkQ.map_smul c a).symm
  | add f g hf hg =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,PolyModule.rep_X,PolyModule.rep_X]
    exact hf (T L hx p i a)

private theorem primaryRead_surjective :
    Function.Surjective (PolyModule.read (T L hx p) (Tc L hx p) (gen L hx p)) := by
  let R := PolyModule.read (T L hx p) (Tc L hx p) (gen L hx p)
  apply LinearMap.range_eq_top.mp
  apply shifted_generates (ops L x) (generators L x) hx.1 (normal_generates hx) p
  · intro j
    exact ⟨PolyModule.vector F j [], by rw [PolyModule.read_vector]; rfl⟩
  · rintro i _ ⟨a,rfl⟩
    exact ⟨X i • a, by rw [PolyModule.read_smul,PolyModule.rep_X]⟩

private theorem primaryTail_stable (d : ℕ) (f : PolyModule.Pol F m) {a : block (ops L x) p}
    (ha : a ∈ primaryTail L hx p d) :
    PolyModule.rep (T L hx p) (Tc L hx p) f a ∈ primaryTail L hx p d := by
  have h (i : Var m) {a : block (ops L x) p} (ha : a ∈ primaryTail L hx p d) :
      T L hx p i a ∈ primaryTail L hx p d := by
    have hle : primaryTail L hx p d ≤ (primaryTail L hx p d).comap (T L hx p i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,w,hw,rfl⟩
      exact Submodule.subset_span ⟨j,i::w,by simp; omega,rfl⟩
    exact hle ha
  induction f using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes]
    exact (primaryTail L hx p d).smul_mem c ha
  | add f g hf hg =>
    rw [map_add,LinearMap.add_apply]
    exact (primaryTail L hx p d).add_mem (hf ha) (hg ha)
  | mul_X f i hf =>
    rw [map_mul,mul_apply_eq_comp,PolyModule.rep_X]
    exact hf (h i ha)

private theorem poly_power (d : ℕ) (f : PolyModule.Pol F m)
    (hf : f ∈ idealOfVars (Var m) F ^ d) : poly L hx p d f = 0 := by
  let R := PolyModule.read (T L hx p) (Tc L hx p) (gen L hx p)
  let N : PolyModule.Kernel F m e :=
    { carrier := { a | R a ∈ primaryTail L hx p d }
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change R (a+b) ∈ primaryTail L hx p d
        rw [map_add]
        exact (primaryTail L hx p d).add_mem ha hb
      smul_mem' := by
        intro f a ha
        change PolyModule.read (T L hx p) (Tc L hx p) (gen L hx p) (f • a) ∈ primaryTail L hx p d
        rw [PolyModule.read_smul]
        exact primaryTail_stable L hx p d f ha }
  have hN : PolyModule.power F m e d ≤ N := (PolyModule.power_le d N).2 (by
    intro j w hw
    change PolyModule.read (T L hx p) (Tc L hx p) (gen L hx p) (PolyModule.vector F j w) ∈ primaryTail L hx p d
    rw [PolyModule.read_vector]
    exact Submodule.subset_span ⟨j,w,hw.ge,rfl⟩)
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := (primaryTail L hx p d).mkQ_surjective b
  obtain ⟨q,rfl⟩ := primaryRead_surjective L hx p a
  rw [poly_mkQ,← PolyModule.read_smul,LinearMap.zero_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hN (Submodule.smul_mem_smul hf Submodule.mem_top)

/-- The truncated action of the ambient coordinates shifted by the
chosen support on the jet of its entire primary block. -/
def primaryJetAlgebraAction (d : ℕ) :
    JetAlgebra F (Var m) d →ₐ[F] Module.End F (PrimaryJet L hx p d) :=
  Ideal.Quotient.liftₐ _ (poly L hx p d) (poly_power L hx p d)

abbrev primaryJetModule (d : ℕ) : Module (JetAlgebra F (Var m) d) (PrimaryJet L hx p d) :=
  Module.compHom _ (primaryJetAlgebraAction L hx p d).toRingHom

theorem primaryJetAlgebraAction_X (d : ℕ) (i : Var m) :
    primaryJetAlgebraAction L hx p d (Ideal.Quotient.mk _ (X i)) =
      primaryJetAction L hx p d i :=
  PolyModule.rep_X _ (primaryJetAction_commute L hx p d) i

private theorem primaryTower (d : ℕ) :
    let _ := primaryJetModule L hx p d
    IsScalarTower F (JetAlgebra F (Var m) d) (PrimaryJet L hx p d) := by
  let _ := primaryJetModule L hx p d
  exact ⟨fun c f a => by
    change primaryJetAlgebraAction L hx p d (c • f) a = c • primaryJetAlgebraAction L hx p d f a
    rw [map_smul]
    rfl⟩

/-- Evaluate the selected free polynomial jets at the projected
generators of the entire primary block. -/
def primaryPositionJetAlgebraMap (P : Finset (Fin e)) (d : ℕ) :
    let _ := primaryJetModule L hx p d
    (P → JetAlgebra F (Var m) d) →ₗ[JetAlgebra F (Var m) d] PrimaryJet L hx p d :=
  let _ := primaryJetModule L hx p d
  Fintype.linearCombination _ (fun j : P => (primaryTail L hx p d).mkQ (gen L hx p j.val))

private theorem mem_selected {N d : ℕ} {P : Finset (Fin e)} {a : Idx (Var m) e N} :
    a ∈ positionTerms P d ↔ a.1 ∈ P ∧ degree a < d := by
  simp [positionTerms,early,and_comm]

omit [IsAlgClosed F] in
private theorem include_selected {N d : ℕ} {P : Finset (Fin e)}
    (a : positionTerms (U := Var m) (n := N) P d) :
    (Band.includeVec _ (Pi.single a 1) : Idx (Var m) e N → F) = Pi.single a.val 1 := by
  funext b
  by_cases he : b = a.val
  · subst b
    simp [Band.includeVec,a.property]
  · by_cases hb : b ∈ positionTerms (U := Var m) (n := N) P d
    · have hs : (⟨b,hb⟩ : positionTerms (U := Var m) (n := N) P d) ≠ a :=
        fun h => he (congrArg Subtype.val h)
      simp [Band.includeVec,hb,hs,he]
    · simp [Band.includeVec,hb,he]

private def basisPolynomial {N : ℕ} (a : Idx (Var m) e N) : PolyModule.Pol F m :=
  ∏ i, X i ^ (a.2 i).val

omit [IsAlgClosed F] in
private theorem basisPolynomial_coeff {N : ℕ} (a b : Idx (Var m) e N) :
    (basisPolynomial (F := F) a).coeff (jetExponentVector b.2) = if b.2 = a.2 then 1 else 0 := by
  rw [basisPolynomial,MvPolynomial.coeff_prod_X_pow]
  have he : Finsupp.indicator Finset.univ (fun i _ => (a.2 i).val) = jetExponentVector a.2 := by
    ext i
    simp [jetExponentVector_apply]
  rw [he]
  simp only [jetExponentVector_injective.eq_iff]

omit [IsAlgClosed F] in
private theorem selected_monomial {N d : ℕ} {P : Finset (Fin e)} (hd : d ≤ N)
    (a : positionTerms (U := Var m) (n := N) P d) :
    positionJetAlgebraEquiv (F := F) (U := Var m) P hd
      (Pi.single (⟨a.val.1,(mem_selected.mp a.property).1⟩ : P)
        (Ideal.Quotient.mk _ (basisPolynomial a.val))) = Pi.single a 1 := by
  funext b
  let ja : P := ⟨a.val.1,(mem_selected.mp a.property).1⟩
  let jb : P := ⟨b.val.1,(mem_selected.mp b.property).1⟩
  let b' : jetExponents (Var m) N d := ⟨b.val.2,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(mem_selected.mp b.property).2⟩⟩
  let f : JetAlgebra F (Var m) d := Ideal.Quotient.mk _ (basisPolynomial a.val)
  change jetAlgebraCoeffs hd ((Pi.single ja f : P → JetAlgebra F (Var m) d) jb) b' = _
  by_cases h : jb = ja
  · rw [h,Pi.single_eq_same]
    change (basisPolynomial (F := F) a.val).coeff (jetExponentVector b.val.2) = _
    rw [basisPolynomial_coeff]
    have hb : b.val.2 = a.val.2 ↔ b = a := by
      refine ⟨fun h₂ => Subtype.ext (Prod.ext (congrArg Subtype.val h) h₂),fun hb => by rw [hb]⟩
    simp [Pi.single_apply,hb]
  · rw [Pi.single_eq_of_ne h,map_zero,Pi.zero_apply,Pi.single_eq_of_ne]
    exact fun hb => h (Subtype.ext (congrArg (fun t => t.val.1) hb))

/-- The truncated polynomial map is the same map as the selected
coefficient read in the full primary jet. -/
theorem primaryPositionJetAlgebraMap_eq {N d : ℕ} (P : Finset (Fin e)) (hd : d ≤ N)
    (a : P → JetAlgebra F (Var m) d) :
    primaryPositionJetAlgebraMap L hx p P d a =
      primaryPositionJetMap L hx p N P d (positionJetAlgebraEquiv P hd a) := by
  let _ := primaryJetModule L hx p d
  let _ := primaryTower L hx p d
  let E := positionJetAlgebraEquiv (F := F) (U := Var m) P hd
  let A := primaryPositionJetAlgebraMap L hx p P d
  let B := primaryPositionJetMap L hx p N P d
  have he : (A.restrictScalars F).comp E.symm.toLinearMap = B := by
    apply (Pi.basisFun F (positionTerms (U := Var m) (n := N) P d)).ext
    intro b
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.restrictScalars_apply]
    let j : P := ⟨b.val.1,(mem_selected.mp b.property).1⟩
    let f := basisPolynomial (F := F) b.val
    have hm : E.symm (Pi.single b 1) = Pi.single j (Ideal.Quotient.mk _ f) := by
      have hh := congrArg E.symm (selected_monomial (F := F) hd b).symm
      rwa [E.symm_apply_apply] at hh
    rw [hm]
    change Fintype.linearCombination _ (fun j : P => (primaryTail L hx p d).mkQ (gen L hx p j.val))
        (Pi.single j (Ideal.Quotient.mk _ f)) = B (Pi.single b 1)
    rw [Fintype.linearCombination_apply_single]
    change poly L hx p d f ((primaryTail L hx p d).mkQ (gen L hx p j.val)) =
      (primaryTail L hx p d).mkQ (read (T L hx p) (Tc L hx p) (gen L hx p) N
        (Band.includeVec _ (Pi.single b 1)))
    rw [poly_mkQ,include_selected b,Box.single]
    rfl
  have hh := LinearMap.congr_fun he (E a)
  change A (E.symm (E a)) = B (E a) at hh
  rwa [E.symm_apply_apply] at hh

theorem primaryPositionJetAlgebraMap_injective {N d : ℕ} (P : Finset (Fin e)) (hd : d ≤ N)
    (h : Function.Injective (primaryPositionJetMap L hx p N P d)) :
    Function.Injective (primaryPositionJetAlgebraMap L hx p P d) := by
  intro a b hab
  apply (positionJetAlgebraEquiv (F := F) (U := Var m) P hd).injective
  apply h
  simpa only [primaryPositionJetAlgebraMap_eq L hx p P hd] using hab

end HilbertQuarter.SplitSpecialization
