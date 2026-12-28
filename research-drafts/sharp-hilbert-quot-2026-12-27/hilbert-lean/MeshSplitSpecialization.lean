import MeshAlgebraicSpread
import MeshChartSpecialization

/-! # Specialization of a selected shifted chart summand -/

noncomputable section
open scoped Classical BigOperators

namespace HilbertQuarter.SplitSpecialization
open Jets Monomial MatrixChart ChartRing ChartPoints Box Matrix BasicOpenColumns
attribute [local instance] varType

variable {m e n v : ℕ} (L Q : Frame m e) [Finite (Col L)] [Finite (Col Q)]
local instance {W : Frame m e} [Finite (Col W)] : Fintype (Col W) := Fintype.ofFinite _

/-- The multiplication matrix has columns indexed by the input basis. -/
def actionMatrix {A : Type} (x : Cell L → A) (i : Var m) : Matrix (Col L) (Col L) A :=
  fun c b => x (.inr (i,b),c)

def shiftedMatrix {A : Type} [CommRing A] (x : Cell L → A) (p : Var m → A) (i : Var m) :
    Matrix (Col L) (Col L) A :=
  actionMatrix L x i + p i • 1

structure SplitData (A : Type) where
  entries : Cell Q → A
  support : Var m → A
  embed : Matrix (Col L) (Col Q) A
  retract : Matrix (Col Q) (Col L) A

def SplitData.map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (D : SplitData L Q A) : SplitData L Q B :=
  ⟨f ∘ D.entries,f ∘ D.support,D.embed.map f,D.retract.map f⟩

/-- The translated chart is an invariant direct summand, with the original
generators projecting to its given generators. -/
structure IsSplit {A : Type} [CommRing A] (x : Cell L → A) (D : SplitData L Q A) : Prop where
  retract_embed : D.retract * D.embed = 1
  embed_ops : ∀ i, actionMatrix L x i * D.embed =
    D.embed * shiftedMatrix Q D.entries D.support i
  retract_ops : ∀ i, D.retract * actionMatrix L x i =
    shiftedMatrix Q D.entries D.support i * D.retract
  retract_generators : ∀ k, D.retract *ᵥ generators L x k = generators Q D.entries k

variable {A B : Type} [CommRing A] [CommRing B]

omit [Finite (Col L)] in
private theorem map_action (f : A →+* B) (x : Cell L → A) (i : Var m) :
    (actionMatrix L x i).map f = actionMatrix L (f ∘ x) i := rfl

omit [Finite (Col L)] in
private theorem map_shifted (f : A →+* B) (x : Cell L → A) (p : Var m → A) (i : Var m) :
    (shiftedMatrix L x p i).map f = shiftedMatrix L (f ∘ x) (f ∘ p) i := by
  ext a b
  by_cases h : a = b <;> simp [shiftedMatrix,actionMatrix,h]

set_option maxHeartbeats 500000 in
theorem IsSplit.map (f : A →+* B) {x : Cell L → A} {D : SplitData L Q A}
    (h : IsSplit L Q x D) : IsSplit L Q (f ∘ x) (D.map L Q f) where
  retract_embed := by
    simpa [SplitData.map,Matrix.map_mul] using congrArg (fun M => M.map f) h.retract_embed
  embed_ops i := by
    simpa only [SplitData.map,Matrix.map_mul,map_action,map_shifted] using
      congrArg (fun M => M.map f) (h.embed_ops i)
  retract_ops i := by
    simpa only [SplitData.map,Matrix.map_mul,map_action,map_shifted] using
      congrArg (fun M => M.map f) (h.retract_ops i)
  retract_generators k := by
    funext b
    change (D.retract.map f *ᵥ (f ∘ generators L x k)) b = f (generators Q D.entries k b)
    rw [← RingHom.map_mulVec,h.retract_generators]

theorem IsSplit.of_map (f : A →+* B) (hf : Function.Injective f)
    {x : Cell L → A} {D : SplitData L Q A}
    (h : IsSplit L Q (f ∘ x) (D.map L Q f)) : IsSplit L Q x D where
  retract_embed := by
    have he : Function.Injective (fun M : Matrix (Col Q) (Col Q) A => M.map f) :=
      fun M N h => Matrix.ext fun a b => hf (congrFun (congrFun h a) b)
    apply he
    simpa [SplitData.map,Matrix.map_mul] using h.retract_embed
  embed_ops i := by
    have he : Function.Injective (fun M : Matrix (Col L) (Col Q) A => M.map f) :=
      fun M N h => Matrix.ext fun a b => hf (congrFun (congrFun h a) b)
    apply he
    simpa only [SplitData.map,Matrix.map_mul,map_action,map_shifted] using h.embed_ops i
  retract_ops i := by
    have he : Function.Injective (fun M : Matrix (Col Q) (Col L) A => M.map f) :=
      fun M N h => Matrix.ext fun a b => hf (congrFun (congrFun h a) b)
    apply he
    simpa only [SplitData.map,Matrix.map_mul,map_action,map_shifted] using h.retract_ops i
  retract_generators k := by
    funext b
    apply hf
    rw [RingHom.map_mulVec]
    exact congrFun (h.retract_generators k) b

section Certificate

variable [NeZero v] (hQ : Valid Q v) (P : Finset (Fin e)) (d : ℕ)

abbrev Selected := positionTerms (U := Var m) (n := v) P d

structure JetRows (A : Type) where
  rows : Matrix (Selected (m := m) P (v := v) d) (Col Q) A
  factor : A
  inverse : A

def JetRows.map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (J : JetRows Q (v := v) P d A) : JetRows Q (v := v) P d B :=
  ⟨J.rows.map f,f J.factor,f J.inverse⟩

structure IsCertificate {A : Type} [CommRing A] (y : Cell Q → A)
    (J : JetRows Q (v := v) P d A) : Prop where
  unit : J.factor * J.inverse = 1
  tail : ∀ a, J.rows *ᵥ tailColumns Q hQ y d a = 0
  selected : ∀ a, J.rows *ᵥ jetColumns Q hQ y P d a = Pi.single a J.factor

private theorem map_tail_entry {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (y : Cell Q → A) (a : TailTerms m e v d) :
    f ∘ tailColumns Q hQ y d a = tailColumns Q hQ (f ∘ y) d a :=
  congrFun (map_tailColumns Q hQ f y d) a

private theorem map_jet_entry {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (y : Cell Q → A) (a : Selected (m := m) P (v := v) d) :
    f ∘ jetColumns Q hQ y P d a = jetColumns Q hQ (f ∘ y) P d a :=
  congrFun (map_jetColumns Q hQ f y P d) a

theorem IsCertificate.of_map {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) {y : Cell Q → A}
    {J : JetRows Q (v := v) P d A} (h : IsCertificate Q hQ P d (f ∘ y) (J.map Q P d f)) :
    IsCertificate Q hQ P d y J where
  unit := hf (by simpa only [map_mul,map_one,JetRows.map] using h.unit)
  tail a := by
    funext b
    apply hf
    rw [RingHom.map_mulVec,map_tail_entry Q hQ,Pi.zero_apply,map_zero]
    exact congrFun (h.tail a) b
  selected a := by
    funext b
    apply hf
    rw [RingHom.map_mulVec,map_jet_entry Q hQ]
    have he := congrFun (h.selected a) b
    by_cases hb : b = a <;> simpa [JetRows.map,Pi.single_apply,hb] using he

theorem IsCertificate.injective {A F : Type} [CommRing A] [Field F]
    (f : A →+* F) {y : Cell Q → A}
    {J : JetRows Q (v := v) P d A} (h : IsCertificate Q hQ P d y J)
    (hy : Normal Q v true (ops Q (f ∘ y)) (generators Q (f ∘ y))) :
    Function.Injective (chartPositionJetMap Q hy P d) := by
  have hr : f J.factor ≠ 0 := by
    intro hc
    have hu := congrArg f h.unit
    rw [map_mul,map_one,hc,zero_mul] at hu
    exact zero_ne_one hu
  have hi := injective_of_cleared_left_inverse f
    (tailColumns Q hQ y d) (jetColumns Q hQ y P d) hr J.rows h.tail h.selected
  rw [map_tailColumns Q hQ,map_jetColumns Q hQ] at hi
  exact (injective_chartPosition_iff Q hQ hy P d).2 hi

theorem exists_certificate {F : Type} [Field F] {y : Cell Q → F}
    (hy : Normal Q v true (ops Q y) (generators Q y))
    (h : Function.Injective (chartPositionJetMap Q hy P d)) :
    ∃ J : JetRows Q (v := v) P d F, IsCertificate Q hQ P d y J := by
  have hi := (injective_chartPosition_iff Q hQ hy P d).1 h
  have hi' : Function.Injective (quotientColumns
      (mapFamily (algebraMap F F) (tailColumns Q hQ y d))
      (mapFamily (algebraMap F F) (jetColumns Q hQ y P d))) := hi
  obtain ⟨a,ha,M,ht,hs⟩ := cleared_left_inverse
    (tailColumns Q hQ y d) (jetColumns Q hQ y P d) hi'
  exact ⟨⟨M,a,a⁻¹⟩,mul_inv_cancel₀ ha,ht,hs⟩

end Certificate

section Open

variable [NeZero v] (hQ : Valid Q v) (P : Finset (Fin e)) (d : ℕ)

omit [NeZero v] in
include hQ in
private theorem normal_map_iff {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (hf : Function.Injective f)
    (y : Cell Q → A) :
    Normal Q v true (ops Q (f ∘ y)) (generators Q (f ∘ y)) ↔
      Normal Q v true (ops Q y) (generators Q y) := by
  rw [← relations_iff (K := k) Q hQ (f ∘ y), ← relations_iff (K := k) Q hQ y]
  constructor
  · intro h g hg
    apply hf
    rw [map_zero,MvPolynomial.comp_aeval_apply y f]
    exact h g hg
  · intro h g hg
    calc
      _ = f (MvPolynomial.aeval y g) := (MvPolynomial.comp_aeval_apply y f g).symm
      _ = 0 := by rw [h g hg,map_zero]

omit [NeZero v] in
include hQ in
private theorem normal_map {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (y : Cell Q → A)
    (hy : Normal Q v true (ops Q y) (generators Q y)) :
    Normal Q v true (ops Q (f ∘ y)) (generators Q (f ∘ y)) := by
  rw [← relations_iff (K := k) Q hQ (f ∘ y)]
  intro g hg
  calc
    _ = f (MvPolynomial.aeval y g) := (MvPolynomial.comp_aeval_apply y f g).symm
    _ = 0 := by rw [(relations_iff (K := k) Q hQ y true).2 hy _ hg,map_zero]

private abbrev Coeff (P : Finset (Fin e)) (d : ℕ) :=
  Cell Q ⊕ Var m ⊕ (Col L × Col Q) ⊕ (Col Q × Col L) ⊕
    (Selected (m := m) P (v := v) d × Col Q) ⊕ Bool

private def getSplit {A : Type} (t : Coeff L Q (v := v) P d → A) : SplitData L Q A :=
  ⟨fun a => t (.inl a),fun i => t (.inr (.inl i)),
    fun a b => t (.inr (.inr (.inl (a,b)))),
    fun a b => t (.inr (.inr (.inr (.inl (a,b)))))⟩

private def getRows {A : Type} (t : Coeff L Q (v := v) P d → A) :
    JetRows Q (v := v) P d A :=
  ⟨fun a b => t (.inr (.inr (.inr (.inr (.inl (a,b)))))),
    t (.inr (.inr (.inr (.inr (.inr true))))),
    t (.inr (.inr (.inr (.inr (.inr false)))))⟩

private def coefficients {A : Type} (D : SplitData L Q A) (J : JetRows Q (v := v) P d A) :
    Coeff L Q (v := v) P d → A
  | .inl a => D.entries a
  | .inr (.inl i) => D.support i
  | .inr (.inr (.inl (a,b))) => D.embed a b
  | .inr (.inr (.inr (.inl (a,b)))) => D.retract a b
  | .inr (.inr (.inr (.inr (.inl (a,b))))) => J.rows a b
  | .inr (.inr (.inr (.inr (.inr true)))) => J.factor
  | .inr (.inr (.inr (.inr (.inr false)))) => J.inverse

include hQ in
set_option maxHeartbeats 800000 in
/-- A specified generic split summand and its selected free jets spread
over a dense basic open. The larger value field is the algebraic closure
of each point's original value field. -/
theorem split_on_basicOpen {k R Qfield G : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Field Qfield] [Algebra R Qfield] [IsFractionRing R Qfield]
    [Field G] [Algebra Qfield G] [Algebra R G] [IsScalarTower R Qfield G]
    [Algebra.IsAlgebraic Qfield G] [Algebra k G] [IsScalarTower k R G]
    (x : Cell L → R) (D : SplitData L Q G) (hD : IsSplit L Q (algebraMap R G ∘ x) D)
    (hy : Normal Q v true (ops Q D.entries) (generators Q D.entries))
    (hJ : Function.Injective (chartPositionJetMap Q hy P d)) :
    ∃ r : R, r ≠ 0 ∧ Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ∧
      ∀ (F : Type) [Field F] [Algebra k F] (ψ : R →ₐ[k] F), ψ r ≠ 0 →
        ∃ D' : SplitData L Q (AlgebraicClosure F),
          IsSplit L Q ((algebraMap F (AlgebraicClosure F)).comp ψ.toRingHom ∘ x) D' ∧
          ∃ hy' : Normal Q v true (ops Q D'.entries) (generators Q D'.entries),
            Function.Injective (chartPositionJetMap Q hy' P d) := by
  obtain ⟨J,hcert⟩ := exists_certificate Q hQ P d hy hJ
  obtain ⟨r,hr,S,_,_,f,t,hf,ht,hopen⟩ :=
    AlgebraicSpread.finite_model (R := R) (Q := Qfield) (coefficients L Q P d D J)
  let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  let _ : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' rfl
  let fk : S →ₐ[k] G := f.restrictScalars k
  let D₀ := getSplit L Q P d t
  let J₀ := getRows L Q P d t
  have hD₀ : D₀.map L Q f.toRingHom = D := by
    change getSplit L Q P d (f ∘ t) = D
    rw [ht]
    rfl
  have hJ₀ : J₀.map Q P d f.toRingHom = J := by
    change getRows L Q P d (f ∘ t) = J
    rw [ht]
    rfl
  have hcoef : f.toRingHom ∘ (algebraMap R S ∘ x) = algebraMap R G ∘ x :=
    funext fun a => f.commutes (x a)
  have hsplit : IsSplit L Q (algebraMap R S ∘ x) D₀ :=
    IsSplit.of_map L Q f.toRingHom hf (by rwa [hcoef,hD₀])
  have hnormal : Normal Q v true (ops Q D₀.entries) (generators Q D₀.entries) := by
    apply (normal_map_iff Q hQ fk hf D₀.entries).1
    have he : fk ∘ D₀.entries = D.entries := congrArg SplitData.entries hD₀
    rwa [he]
  have hcert₀ : IsCertificate Q hQ P d D₀.entries J₀ :=
    IsCertificate.of_map Q hQ P d f.toRingHom hf
      (by rw [show f.toRingHom ∘ D₀.entries = D.entries from congrArg SplitData.entries hD₀,hJ₀]
          exact hcert)
  refine ⟨r,hr,basicOpen_dense r hr,?_⟩
  intro F _ _ ψ hψ
  obtain ⟨σ,hσ⟩ := hopen F ψ.toRingHom hψ
  let ψ' : R →ₐ[k] AlgebraicClosure F := (IsScalarTower.toAlgHom k F _).comp ψ
  let σk : S →ₐ[k] AlgebraicClosure F :=
    ⟨σ,fun a => by
      change σ (algebraMap k S a) = _
      rw [IsScalarTower.algebraMap_apply k R S]
      exact (DFunLike.congr_fun hσ (algebraMap k R a)).trans (ψ'.commutes a)⟩
  let D' := D₀.map L Q σ
  have hy' : Normal Q v true (ops Q D'.entries) (generators Q D'.entries) :=
    normal_map Q hQ σk D₀.entries hnormal
  refine ⟨D',?_,hy',hcert₀.injective Q hQ P d σ hy'⟩
  have hs := hsplit.map L Q σ
  change IsSplit L Q ((σ.comp (algebraMap R S)) ∘ x) D' at hs
  rwa [hσ] at hs

end Open

end HilbertQuarter.SplitSpecialization
