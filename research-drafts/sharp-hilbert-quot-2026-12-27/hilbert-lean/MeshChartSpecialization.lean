import MeshChartJets
import MeshBasicOpenColumns

/-!
# Spreading specified free jets in an integral punctual chart family

Both the degree tail and the selected jet columns are represented by
the same word polynomials before and after specialization.
-/

noncomputable section
namespace HilbertQuarter.Box
open scoped Classical
open ChartRing ChartPoints MatrixChart Monomial Jets BasicOpenColumns

attribute [local instance] varType

variable {m e n : ℕ} [NeZero n] (L : Frame m e) [Finite (Col L)] (hL : Valid L n)

local instance : Fintype (Col L) := Fintype.ofFinite _

include hL in
private theorem exists_uniform_word (a : Idx (Var m) e n) :
    ∃ t : Fin e × List (Var m), ∀ (F : Type) [Field F] (x : Cell L → F)
      (hx : Normal L n true (ops L x) (generators L x)),
      punctualRead L hx (Pi.single a 1) = applyWord (ops L x) (generators L x t.1) t.2 := by
  induction a using reach with
  | base b =>
    refine ⟨(b, []),?_⟩
    intro F _ x hx
    exact generator (ops L x) hx.1 (generators L x) b
  | hs b i hb ih =>
    obtain ⟨⟨b₀,w⟩,hw⟩ := ih
    refine ⟨(b₀,i::w),?_⟩
    intro F _ x hx
    change punctualRead L hx (Pi.single (up b i hb) 1) = _
    rw [← up_move b i hb, punctualRead_action L hL hx, hw F x hx]
    rfl

private def boxWord (a : Idx (Var m) e n) : Fin e × List (Var m) :=
  (exists_uniform_word L hL a).choose

variable {R F : Type} [CommRing R] [CommRing F]

def chartBoxColumn (x : Cell L → R) (a : Idx (Var m) e n) : Space L R :=
  applyWord (ops L x) (generators L x (boxWord L hL a).1) (boxWord L hL a).2

def TailTerms (m e n d : ℕ) := {a : Idx (Var m) e n // d ≤ degree a}

def tailColumns (x : Cell L → R) (d : ℕ) (a : TailTerms m e n d) : Space L R :=
  chartBoxColumn L hL x a.val

def jetColumns (x : Cell L → R) (P : Finset (Fin e)) (d : ℕ)
    (a : positionTerms (U := Var m) (n := n) P d) : Space L R :=
  chartBoxColumn L hL x a.val

omit [NeZero n] in
include hL in
private theorem map_word_column (ψ : R →+* F) (x : Cell L → R)
    (b : Fin e) (w : List (Var m)) (c : Col L) :
    ψ (applyWord (ops L x) (generators L x b) w c) =
      applyWord (ops L (ψ ∘ x)) (generators L (ψ ∘ x) b) w c := by
  induction w generalizing c with
  | nil => rfl
  | cons i w ih =>
    rw [applyWord, applyWord, apply_ops L hL, apply_ops L hL, map_list_sum]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    change ψ (applyWord (ops L x) (generators L x b) w a * x (.inr (i,a),c)) =
      applyWord (ops L (ψ ∘ x)) (generators L (ψ ∘ x) b) w a * ψ (x (.inr (i,a),c))
    rw [map_mul, ih]

theorem map_tailColumns (ψ : R →+* F) (x : Cell L → R) (d : ℕ) :
    mapFamily ψ (tailColumns L hL x d) = tailColumns L hL (ψ ∘ x) d := by
  funext a c
  exact map_word_column L hL ψ x _ _ c

theorem map_jetColumns (ψ : R →+* F) (x : Cell L → R) (P : Finset (Fin e)) (d : ℕ) :
    mapFamily ψ (jetColumns L hL x P d) = jetColumns L hL (ψ ∘ x) P d := by
  funext a c
  exact map_word_column L hL ψ x _ _ c

section Field
variable {E : Type} [Field E] {x : Cell L → E}
  (hx : Normal L n true (ops L x) (generators L x))

theorem chartBoxColumn_read (a : Idx (Var m) e n) :
    chartBoxColumn L hL x a = punctualRead L hx (Pi.single a 1) :=
  ((exists_uniform_word L hL a).choose_spec E x hx).symm

include hx in
theorem span_tailColumns (d : ℕ) :
    Submodule.span E (Set.range (tailColumns L hL x d)) = chartTail L x d := by
  rw [← punctualRead_tail L hL hx]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨Pi.single a.val 1, axis_tail a.property, (chartBoxColumn_read L hL hx a.val).symm⟩
  · rw [Submodule.map_le_iff_le_comap]
    apply tail_le
    intro a ha
    change punctualRead L hx (Pi.single a 1) ∈ Submodule.span E (Set.range (tailColumns L hL x d))
    rw [← chartBoxColumn_read L hL hx]
    exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩

omit [NeZero n] in
private theorem include_single {P : Finset (Fin e)} {d : ℕ}
    (a : positionTerms (U := Var m) (n := n) P d) :
    (Band.includeVec _ (Pi.single a 1) : Idx (Var m) e n → E) = Pi.single a.val 1 := by
  funext b
  by_cases he : b = a.val
  · subst b
    simp [Band.includeVec, a.property]
  · by_cases hb : b ∈ positionTerms (U := Var m) (n := n) P d
    · have hs : (⟨b,hb⟩ : positionTerms (U := Var m) (n := n) P d) ≠ a :=
        fun h => he (congrArg Subtype.val h)
      simp [Band.includeVec,hb,hs,he]
    · simp [Band.includeVec,hb,he]

theorem chartPosition_eq_columns (P : Finset (Fin e)) (d : ℕ) :
    chartPositionJetMap L hx P d =
      (chartTail L x d).mkQ.comp (columnMap (jetColumns L hL x P d)) := by
  apply (Pi.basisFun E (positionTerms (U := Var m) (n := n) P d)).ext
  intro a
  simp only [Pi.basisFun_apply, LinearMap.comp_apply]
  rw [columnMap_single]
  unfold chartPositionJetMap readJet
  simp only [LinearMap.comp_apply, include_single]
  change (chartTail L x d).mkQ (punctualRead L hx (Pi.single a.val 1)) =
    (chartTail L x d).mkQ (chartBoxColumn L hL x a.val)
  rw [chartBoxColumn_read L hL hx]

theorem injective_chartPosition_iff (P : Finset (Fin e)) (d : ℕ) :
    Function.Injective (chartPositionJetMap L hx P d) ↔
      Function.Injective (quotientColumns (tailColumns L hL x d) (jetColumns L hL x P d)) := by
  rw [chartPosition_eq_columns L hL hx P d, quotientColumns, span_tailColumns L hL hx d]

theorem chartPosition_independence (P : Finset (Fin e)) (d : ℕ) :
    Function.Injective (chartPositionJetMap L hx P d) ↔
      LinearIndependent E (fun a => (chartTail L x d).mkQ (jetColumns L hL x P d a)) := by
  rw [injective_chartPosition_iff L hL hx, quotientColumns_injective_iff, span_tailColumns L hL hx d]

end Field
section IntegralFamily
variable {k R Q : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Field Q] [Algebra R Q] [IsFractionRing R Q] [Algebra k Q] [IsScalarTower k R Q]

def punctualEntries {A : Type} [CommRing A] [Algebra k A]
    (z : ChartRing.Ring k L n true →ₐ[k] A) : Cell L → A :=
  ChartPoints.entries (relations k L n true) z

omit [NeZero n] in
include hL in
theorem punctualEntries_normal {A : Type} [CommRing A] [Algebra k A]
    (z : ChartRing.Ring k L n true →ₐ[k] A) :
    Normal L n true (ops L (punctualEntries L z)) (generators L (punctualEntries L z)) :=
  (ChartPoints.points k A L hL true z).property

/-- The specified generator positions give free jets at every field-valued
point of a dense basic open of the integral chart family. -/
theorem chart_positions_on_basicOpen (z : ChartRing.Ring k L n true →ₐ[k] R)
    (P : Finset (Fin e)) (d : ℕ)
    (h : Function.Injective (chartPositionJetMap L
      (punctualEntries_normal L hL ((IsScalarTower.toAlgHom k R Q).comp z)) P d)) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] [Algebra k F] (ψ : R →ₐ[k] F), ψ r ≠ 0 →
        Function.Injective (chartPositionJetMap L
          (punctualEntries_normal L hL (ψ.comp z)) P d) := by
  let x := punctualEntries L z
  have hg : Function.Injective (quotientColumns
      (mapFamily (algebraMap R Q) (tailColumns L hL x d))
      (mapFamily (algebraMap R Q) (jetColumns L hL x P d))) := by
    rw [map_tailColumns, map_jetColumns]
    exact (injective_chartPosition_iff L hL
      (punctualEntries_normal L hL ((IsScalarTower.toAlgHom k R Q).comp z)) P d).mp h
  obtain ⟨r, hr, hopen⟩ := exists_generic_open (tailColumns L hL x d) (jetColumns L hL x P d) hg
  refine ⟨r, hr, basicOpen_dense r hr, ?_⟩
  intro F _ _ ψ hψ
  have hf := hopen F ψ.toRingHom hψ
  rw [map_tailColumns, map_jetColumns] at hf
  exact (injective_chartPosition_iff L hL
    (punctualEntries_normal L hL (ψ.comp z)) P d).mpr hf

end IntegralFamily

end HilbertQuarter.Box
