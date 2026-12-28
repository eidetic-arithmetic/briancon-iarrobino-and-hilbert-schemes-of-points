import MeshChartIdeal

/-! # Truncated polynomial modules on selected chart positions -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open ChartRing ChartPoints MatrixChart Jets MvPolynomial
attribute [local instance] varType

section Source

variable {F U : Type} [Field F] [Fintype U] [DecidableEq U] {e n d : ℕ}

private theorem mem_position_iff {P : Finset (Fin e)} {b : Idx U e n} :
    b ∈ positionTerms P d ↔ b.1 ∈ P ∧ degree b < d := by
  simp [positionTerms, early, and_comm]

private def positionPair (P : Finset (Fin e)) :
    positionTerms (U := U) (n := n) P d ≃ P × jetExponents U n d where
  toFun b := (⟨b.val.1,(mem_position_iff.mp b.property).1⟩,
    ⟨b.val.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_position_iff.mp b.property).2⟩⟩)
  invFun b := ⟨(b.1,b.2),mem_position_iff.mpr ⟨b.1.property,(Finset.mem_filter.mp b.2.property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Identify the selected coefficient vectors with the free module
on the corresponding positions over the truncated polynomial algebra. -/
def positionJetAlgebraEquiv (P : Finset (Fin e)) (h : d ≤ n) :
    (P → JetAlgebra F U d) ≃ₗ[F] (positionTerms (U := U) (n := n) P d → F) where
  toFun z b := jetAlgebraCoeffs h (z (positionPair P b).1) (positionPair P b).2
  invFun z j := (jetAlgebraCoeffs h).symm (fun a => z ((positionPair P).symm (j,a)))
  left_inv z := by funext j; simp
  right_inv z := by funext j; simp
  map_add' z w := by funext j; simp
  map_smul' c z := by funext j; simp

private theorem jetAlgebraCoeffs_mk (h : d ≤ n) (f : MvPolynomial U F)
    (b : jetExponents U n d) :
    jetAlgebraCoeffs h (Ideal.Quotient.mk _ f) b = f.coeff (jetExponentVector b.val) := rfl

private def lowerPosition (b : Idx U e n) (i : U) : Idx U e n :=
  set b i ⟨(b.2 i).val - 1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) (b.2 i).isLt⟩

private theorem lowerPosition_mem {P : Finset (Fin e)} (i : U)
    (b : positionTerms (U := U) (n := n) P d) : lowerPosition b.val i ∈ positionTerms P d := by
  have hb := mem_position_iff.mp b.property
  refine mem_position_iff.mpr ⟨hb.1,?_⟩
  have he := degree_set b.val i ⟨(b.val.2 i).val - 1,by have := (b.val.2 i).isLt; omega⟩
  change degree (lowerPosition b.val i) + (b.val.2 i).val =
    degree b.val + ((b.val.2 i).val - 1) at he
  omega

omit [Fintype U] in
private theorem lowerPosition_step (b a : Idx U e n) (i : U) (h : (a.2 i).val+1<n) :
    set a i ⟨_,h⟩ = b ↔ (b.2 i).val ≠ 0 ∧ a = lowerPosition b i := by
  constructor
  · intro he
    subst b
    constructor
    · simp [set]
    · simp [lowerPosition, set, Function.update_idem]
  · rintro ⟨hb,rfl⟩
    refine Prod.ext (by rfl) ?_
    funext j
    by_cases hij : j=i
    · subst j
      apply Fin.ext
      simp [set,lowerPosition]
      omega
    · simp [lowerPosition,set,hij]

private theorem positionAction_apply (P : Finset (Fin e)) (i : U)
    (z : positionTerms (U := U) (n := n) P d → F)
    (b : positionTerms (U := U) (n := n) P d) :
    positionAction P d i z b = if (b.val.2 i).val = 0 then 0
      else z ⟨lowerPosition b.val i,lowerPosition_mem i b⟩ := by
  classical
  change ∑ a : positionTerms P d, column (0 : U × Fin n → F) i a.val b.val * z a = _
  by_cases hb : (b.val.2 i).val = 0
  · rw [ite_eq_left hb]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : (a.val.2 i).val+1<n
    · have he : set a.val i ⟨_,ha⟩ ≠ b.val := fun he => ((lowerPosition_step _ _ _ ha).mp he).1 hb
      simp [column,ha,he]
    · simp [column,ha]
  · rw [ite_eq_right hb]
    let a₀ : positionTerms (U := U) (n := n) P d := ⟨lowerPosition b.val i,lowerPosition_mem i b⟩
    rw [Finset.sum_eq_single a₀]
    · have h : (a₀.val.2 i).val+1<n := by
        change ((lowerPosition b.val i).2 i).val+1<n
        have hlt := (b.val.2 i).isLt
        simp [lowerPosition,set]
        omega
      have he := (lowerPosition_step b.val a₀.val i h).mpr ⟨hb,rfl⟩
      simp [column,h,he,a₀]
    · intro a _ hne
      by_cases h : (a.val.2 i).val+1<n
      · have he : set a.val i ⟨_,h⟩ ≠ b.val := fun he =>
          hne (Subtype.ext ((lowerPosition_step _ _ _ h).mp he).2)
        simp [column,h,he]
      · simp [column,h]
    · simp

private theorem lowerExponent (b : Idx U e n) (i : U) :
    jetExponentVector (lowerPosition b i).2 = jetExponentVector b.2 - Finsupp.single i 1 := by
  ext j
  rw [Finsupp.tsub_apply,jetExponentVector_apply,jetExponentVector_apply]
  by_cases hij : j=i
  · subst j
    simp [lowerPosition,set]
  · simp [lowerPosition,set,hij]

/-- Multiplication by a coordinate on the truncated algebra becomes the
finite shift on the selected coefficient space. -/
theorem positionJetAlgebraEquiv_X (P : Finset (Fin e)) (h : d ≤ n) (i : U)
    (z : P → JetAlgebra F U d) :
    positionJetAlgebraEquiv P h (fun j => Ideal.Quotient.mk _ (X i) * z j) =
      positionAction P d i (positionJetAlgebraEquiv P h z) := by
  funext b
  rw [positionAction_apply]
  let j : P := (positionPair P b).1
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (z j)
  have hj : (positionPair P ⟨lowerPosition b.val i,lowerPosition_mem i b⟩).1 = j := rfl
  change jetAlgebraCoeffs h (Ideal.Quotient.mk _ (X i) * z j) (positionPair P b).2 = _
  rw [← hf, ← map_mul,jetAlgebraCoeffs_mk,coeff_X_mul']
  by_cases hb : (b.val.2 i).val = 0
  · simp [hb,Finsupp.mem_support_iff,positionPair,jetExponentVector_apply]
  · have hm : i ∈ (jetExponentVector b.val.2).support := by simpa [jetExponentVector_apply] using hb
    rw [ite_eq_right hb]
    change (if i ∈ (jetExponentVector b.val.2).support then _ else _) =
      jetAlgebraCoeffs h (z _) (positionPair P ⟨lowerPosition b.val i,lowerPosition_mem i b⟩).2
    rw [ite_eq_left hm,hj,← hf,jetAlgebraCoeffs_mk]
    change f.coeff (jetExponentVector b.val.2 - Finsupp.single i 1) =
      f.coeff (jetExponentVector (lowerPosition b.val i).2)
    rw [lowerExponent]

end Source

section Target

open Monomial Module

variable {F : Type} [Field F] {m e n : ℕ}
  (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
  (hx : Normal L n true (ops L x) (generators L x))

include hx in
private theorem chartJetAction_commute (d : ℕ) (i j : Var m) :
    Commute (chartJetAction L x d i) (chartJetAction L x d j) := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (chartTail L x d).mkQ_surjective z
  change (chartTail L x d).mkQ ((ops L x i * ops L x j) v) =
    (chartTail L x d).mkQ ((ops L x j * ops L x i) v)
  rw [(hx.1 i j).eq]

private abbrev chartJetPolyAction (d : ℕ) :=
  PolyModule.rep (chartJetAction L x d) (chartJetAction_commute L hx d)

private theorem chartJetPolyAction_mkQ (d : ℕ) (p : PolyModule.Pol F m) (v : Space L F) :
    chartJetPolyAction L hx d p ((chartTail L x d).mkQ v) =
      (chartTail L x d).mkQ (PolyModule.rep (ops L x) hx.1 p v) := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes]
    change a • (chartTail L x d).mkQ v = (chartTail L x d).mkQ (a • v)
    exact ((chartTail L x d).mkQ.map_smul a v).symm
  | add p q hp hq =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,PolyModule.rep_X,PolyModule.rep_X]
    exact hp (ops L x i v)

include hx in
private theorem chartPolyRead_surjective : Function.Surjective
    (PolyModule.read (ops L x) hx.1 (generators L x)) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (ChartPoints.basis L F).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact ⟨PolyModule.vector F a.val.2 (word a.val.1),by rw [PolyModule.read_vector,hx.2.1]⟩

private theorem chartJetPolyAction_power (d : ℕ) (p : PolyModule.Pol F m)
    (hp : p ∈ idealOfVars (Var m) F ^ d) : chartJetPolyAction L hx d p = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (chartTail L x d).mkQ_surjective z
  obtain ⟨f,rfl⟩ := chartPolyRead_surjective L hx v
  rw [chartJetPolyAction_mkQ,← PolyModule.read_smul,LinearMap.zero_apply,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero, chartTail_eq_power L hx]
  refine ⟨p • f,?_ ,rfl⟩
  exact Submodule.smul_mem_smul hp Submodule.mem_top

/-- The word-tail quotient carries the actual action of the coordinate
algebra modulo the stated power of its maximal ideal. -/
def chartJetAlgebraAction (d : ℕ) : JetAlgebra F (Var m) d →ₐ[F] Module.End F (ChartJet L x d) :=
  Ideal.Quotient.liftₐ _ (chartJetPolyAction L hx d) (chartJetPolyAction_power L hx d)

private theorem chartJetAlgebraAction_mk (d : ℕ) (f : MvPolynomial (Var m) F) :
    chartJetAlgebraAction L hx d (Ideal.Quotient.mk _ f) = chartJetPolyAction L hx d f := rfl

abbrev chartJetModule (d : ℕ) : Module (JetAlgebra F (Var m) d) (ChartJet L x d) :=
  Module.compHom _ (chartJetAlgebraAction L hx d).toRingHom

variable [NeZero n]

/-- The canonical map from the selected free jets to the original quotient
is linear over the truncated polynomial algebra itself. -/
def chartPositionJetAlgebraMap (hL : Valid L n) (P : Finset (Fin e)) {d : ℕ} (hd : d ≤ n) :
    letI := chartJetModule L hx d
    (P → JetAlgebra F (Var m) d) →ₗ[JetAlgebra F (Var m) d] ChartJet L x d := by
  letI := chartJetModule L hx d
  let φ := (chartPositionJetMap L hx P d).comp (positionJetAlgebraEquiv P hd).toLinearMap
  have hφ : ∀ (f : MvPolynomial (Var m) F) (z : P → JetAlgebra F (Var m) d),
      φ (fun j => Ideal.Quotient.mk _ f * z j) = chartJetPolyAction L hx d f (φ z) := by
    intro f z
    induction f using MvPolynomial.induction_on generalizing z with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      have h : ∀ j, Ideal.Quotient.mk (idealOfVars (Var m) F ^ d)
          (algebraMap F (MvPolynomial (Var m) F) c) * z j = c • z j := fun j =>
        (Algebra.smul_def c (z j)).symm
      rw [show (fun j => Ideal.Quotient.mk (idealOfVars (Var m) F ^ d)
          (algebraMap F (MvPolynomial (Var m) F) c) * z j) = c • z from funext h]
      simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self]
      exact φ.map_smul c z
    | add f g hf hg =>
      have hfun : (fun j => Ideal.Quotient.mk (idealOfVars (Var m) F ^ d) (f+g) * z j) =
          (fun j => Ideal.Quotient.mk (idealOfVars (Var m) F ^ d) f * z j) +
          (fun j => Ideal.Quotient.mk (idealOfVars (Var m) F ^ d) g * z j) := by
        funext j
        simp [add_mul]
      rw [hfun, map_add, hf, hg, map_add, LinearMap.add_apply]
    | mul_X f i hf =>
      simp only [map_mul,mul_assoc,mul_apply_eq_comp,PolyModule.rep_X]
      rw [hf (fun j => Ideal.Quotient.mk _ (X i) * z j)]
      congr 1
      change chartPositionJetMap L hx P d (positionJetAlgebraEquiv P hd (fun j => _)) = _
      rw [positionJetAlgebraEquiv_X]
      exact chartPositionJetMap_intertwines L hL hx (punctual_record L hL hx F).1 P d i _
  exact { toFun := φ
          map_add' := φ.map_add
          map_smul' := by
            intro a z
            obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
            change φ (fun j => Ideal.Quotient.mk _ f * z j) =
              chartJetAlgebraAction L hx d (Ideal.Quotient.mk _ f) (φ z)
            rw [chartJetAlgebraAction_mk,hφ] }

theorem chartPositionJetAlgebraMap_injective (hL : Valid L n) (P : Finset (Fin e))
    {d : ℕ} (hd : d ≤ n) (hi : Function.Injective (chartPositionJetMap L hx P d)) :
    Function.Injective (chartPositionJetAlgebraMap L hx hL P hd) :=
  hi.comp (positionJetAlgebraEquiv P hd).injective

end Target
theorem chartJetAlgebraAction_quotient {F : Type} [Field F] {m e n : ℕ}
    (L : Frame m e) [Finite (Col L)] {x : Cell L → F}
    (hx : Normal L n true (ops L x) (generators L x))
    (d : ℕ) (p : PolyModule.Pol F m) (u : Space L F) :
    chartJetAlgebraAction L hx d (Ideal.Quotient.mk _ p) ((chartTail L x d).mkQ u) =
      (chartTail L x d).mkQ (PolyModule.rep (ops L x) hx.1 p u) := by
  rw [chartJetAlgebraAction_mk]
  exact chartJetPolyAction_mkQ L hx d p u
end HilbertQuarter.Box
