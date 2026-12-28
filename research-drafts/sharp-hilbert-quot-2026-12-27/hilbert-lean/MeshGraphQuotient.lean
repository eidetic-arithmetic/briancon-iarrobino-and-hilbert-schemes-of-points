import MeshGraphRecovery
import CoordinateChart

/-! # A normalized chart of a quotient by graph relations -/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.Mesh
open ChartPoints CoordinateChart ChartRing MatrixChart Jets Module Matrix Monomial
attribute [local instance] varType

variable {F M A J : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype A] [Fintype J]

private def graphRelations (u : A → M) (v : J → M) (c : A × J → F) : (A → F) →ₗ[F] M :=
  Fintype.linearCombination F u -
    (Fintype.linearCombination F v).comp ((Matrix.of fun j a => c (a,j)).mulVecLin)

/-- The span of the graph relations, with the complementary columns
retained in the quotient. -/
abbrev GraphRelationSubmodule (u : A → M) (v : J → M) (c : A × J → F) :=
  (graphRelations u v c).range

private theorem direct_coefficients {u : A → M} {v : J → M}
    (h : LinearIndependent F (Sum.elim u v)) {a : A → F} {b : J → F}
    (he : Fintype.linearCombination F u a = Fintype.linearCombination F v b) : a = 0 ∧ b = 0 := by
  have hc : ∑ i : A ⊕ J, (Sum.elim a (-b) i) • (Sum.elim u v i) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,
      ← Fintype.linearCombination_apply,he,add_neg_cancel]
  have hz := Fintype.linearIndependent_iff.mp h _ hc
  exact ⟨funext (fun i => hz (.inl i)),funext (fun j => neg_eq_zero.mp (hz (.inr j)))⟩

private theorem graphRelations_injective {u : A → M} {v : J → M}
    (h : LinearIndependent F (Sum.elim u v)) (c : A × J → F) :
    Function.Injective (graphRelations u v c) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro a ha
  have he := sub_eq_zero.mp ha
  exact (direct_coefficients h he).1

private theorem graph_surviving_injective {u : A → M} {v : J → M}
    (h : LinearIndependent F (Sum.elim u v)) (c : A × J → F) :
    Function.Injective ((graphRelations u v c).range.mkQ.comp (Fintype.linearCombination F v)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro b hb
  change (graphRelations u v c).range.mkQ (Fintype.linearCombination F v b) = 0 at hb
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hb
  obtain ⟨a,ha⟩ := hb
  let w := (Matrix.of fun j a => c (a,j)) *ᵥ a
  change Fintype.linearCombination F u a - Fintype.linearCombination F v w =
    Fintype.linearCombination F v b at ha
  have he : Fintype.linearCombination F u a = Fintype.linearCombination F v (b+w) := by
    rw [map_add,← sub_eq_iff_eq_add]
    exact ha
  obtain ⟨ha',hb'⟩ := direct_coefficients h he
  have hw : w = 0 := by simp [w,ha']
  simpa only [hw,add_zero] using hb'

private theorem graph_relation_mk (u : A → M) (v : J → M) (c : A × J → F) (a : A) :
    (graphRelations u v c).range.mkQ (u a) =
      (graphRelations u v c).range.mkQ (Fintype.linearCombination F v (fun j => c (a,j))) := by
  apply sub_eq_zero.mp
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨Pi.single a 1,?_⟩
  have he : (Matrix.of fun j a => c (a,j)) *ᵥ (Pi.single a 1 : A → F) = fun j => c (a,j) := by
    simp
  change Fintype.linearCombination F u (Pi.single a 1) -
    Fintype.linearCombination F v ((Matrix.of fun j a => c (a,j)) *ᵥ Pi.single a 1) = _
  rw [he,Fintype.linearCombination_apply_single,one_smul]

section Normalization

variable {K : Type} [Field K] [Algebra K F] [FiniteDimensional F M] {m e : ℕ}
  (T : Var m → Module.End F M) (g : Fin e → M)

/-- An expression in the given generators and coordinate actions with
coefficients fixed over the coefficient field. -/
abbrev WordCombination (K : Type) (m e : ℕ) := List (K × Fin e × List (Var m))

def wordRead (w : WordCombination K m e) : M :=
  (w.map fun z => algebraMap K F z.1 • applyWord T (g z.2.1) z.2.2).sum

/-- Quotienting by graph relations between independent socle vectors gives
an actual punctual chart of the expected length. Fixed word expressions
for those vectors recover every graph coefficient over the chart field. -/
theorem graph_quotient_chart
    (_hc : ∀ i j, Commute (T i) (T j)) (_hg : Generates T g) (_he : Ends T g)
    (u : A → M) (v : J → M) (_hlin : LinearIndependent F (Sum.elim u v))
    (_hu : ∀ i a, T i (u a) = 0) (_hv : ∀ i j, T i (v j) = 0)
    (U : A → WordCombination K m e) (V : J → WordCombination K m e)
    (_hU : ∀ a, wordRead T g (U a) = u a) (_hV : ∀ j, wordRead T g (V j) = v j)
    (c : A × J → F) (_hAI : AlgebraicIndependent K c) :
    ∃ (L : Frame m e) (hL : Valid L (finrank F M-Fintype.card A)),
      let _ := colType L hL
      ∃ (x : Cell L → F) (R : M →ₗ[F] Space L F),
        Normal L (finrank F M-Fintype.card A) true (ops L x) (generators L x) ∧
        Function.Surjective R ∧ LinearMap.ker R = GraphRelationSubmodule u v c ∧
        (∀ i y, R (T i y) = ops L x i (R y)) ∧ (∀ j, R (g j) = generators L x j) ∧
        ((Fintype.card (A × J) : ℕ) : Cardinal) ≤ Parameters.count K x ∧
        ((Fintype.card (A × J) : ℕ) : WithBot ℕ∞) ≤
          ringKrullDim (ChartRing.Ring K L (finrank F M-Fintype.card A) true) := by
  let f := graphRelations u v c
  let W := f.range
  have hs (i : Var m) : W ≤ W.comap (T i) := by
    rintro _ ⟨a,rfl⟩
    have hz : T i (f a) = 0 := by
      change T i (_-_) = 0
      simp [Fintype.linearCombination_apply,map_sum,map_smul,_hu,_hv]
    change T i (f a) ∈ W
    rw [hz]
    exact W.zero_mem
  let Tq (i : Var m) := W.mapQ W (T i) (hs i)
  let gq := W.mkQ ∘ g
  have hcomm (i j : Var m) : Commute (Tq i) (Tq j) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := W.mkQ_surjective x
    change W.mkQ ((T i*T j) y) = W.mkQ ((T j*T i) y)
    rw [(_hc i j).eq]
  have hgen : Generates Tq gq := by
    intro D hd hD
    have ht : D.comap W.mkQ = ⊤ := _hg _ hd (fun i y hy => hD i _ hy)
    refine top_unique (fun y _ => ?_)
    obtain ⟨z,rfl⟩ := W.mkQ_surjective y
    change z ∈ D.comap W.mkQ
    rw [ht]; trivial
  have hword (j : Fin e) (w : List (Var m)) :
      W.mkQ (applyWord T (g j) w) = applyWord Tq (gq j) w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [applyWord,applyWord,← ih]
      rfl
  obtain ⟨cap,hcap⟩ := _he
  have hends : Ends Tq gq := ⟨cap,fun j w hw => by rw [← hword,hcap j w hw,map_zero]⟩
  have hdim : finrank F (M ⧸ W) = finrank F M-Fintype.card A := by
    have ht := W.finrank_quotient_add_finrank
    change _ + finrank F f.range = _ at ht
    rw [LinearMap.finrank_range_of_inj (graphRelations_injective _hlin c),finrank_pi] at ht
    omega
  obtain ⟨L,hL,x,E,hN,hD,hG⟩ := CoordinateChart.normalize Tq gq true hcomm hgen hdim (fun _ => hends)
  let _ := colType L hL
  let R := E.toLinearMap.comp W.mkQ
  refine ⟨L,hL,x,R,hN,E.surjective.comp W.mkQ_surjective,?_ ,?_ ,hG,?_⟩
  · have hz : LinearMap.ker E.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr E.injective
    change LinearMap.ker (E.toLinearMap.comp W.mkQ) = W
    rw [LinearMap.ker_comp,hz,Submodule.comap_bot,Submodule.ker_mkQ]
  · exact fun i y => hD i (W.mkQ y)
  have hrew (j : Fin e) (w : List (Var m)) :
      R (applyWord T (g j) w) = applyWord (ops L x) (generators L x j) w := by
    rw [show R (applyWord T (g j) w) = E (W.mkQ (applyWord T (g j) w)) from rfl,hword]
    induction w with
    | nil => exact hG j
    | cons i w ih => rw [applyWord,applyWord,hD,ih]
  let p (w : WordCombination K m e) (i : Col L) : MvPolynomial (Cell L) K :=
    (w.map fun z => MvPolynomial.C z.1 * KrullChart.poly (vec L z.2.1 z.2.2 i)).sum
  have hread (w : WordCombination K m e) (i : Col L) :
      MvPolynomial.aeval x (p w i) = R (wordRead T g w) i := by
    induction w with
    | nil => simp [p,wordRead]
    | cons a w ih =>
      simp only [p,wordRead,List.map_cons,List.sum_cons,map_add,map_mul,MvPolynomial.aeval_C,
        ChartPoints.eval_vec L hL,Pi.add_apply,map_smul,Pi.smul_apply,smul_eq_mul,hrew] at ih ⊢
      rw [ih]
  let cols : Matrix (Col L) J (MvPolynomial (Cell L) K) := fun i j => p (V j) i
  let rows (a : A) (i : Col L) := p (U a) i
  have hid (z : J → F) : cols.map (MvPolynomial.aeval x) *ᵥ z = R (Fintype.linearCombination F v z) := by
    funext i
    change (∑ j, MvPolynomial.aeval x (p (V j) i) * z j) = _
    simp only [hread,_hV,
      Fintype.linearCombination_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hinj : Function.Injective (cols.map (MvPolynomial.aeval x)).mulVec := by
    intro z z' h
    have hh := graph_surviving_injective _hlin c
    apply hh
    apply E.injective
    exact (hid z).symm.trans (h.trans (hid z'))
  have hrel (a : A) : cols.map (MvPolynomial.aeval x) *ᵥ (fun j => c (a,j)) =
      fun i => MvPolynomial.aeval x (rows a i) := by
    rw [hid]
    funext i
    rw [show rows a i = p (U a) i from rfl,hread,_hU]
    exact congrFun (congrArg E (graph_relation_mk u v c a).symm) i
  exact ⟨ChartRank.graph_count hL x cols rows c _hAI hinj hrel,
    ChartRank.graph_detect hL true x hN cols rows c _hAI hinj hrel⟩

end Normalization
end HilbertQuarter.Mesh
