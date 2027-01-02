import RelativeQuotFamilyDescent
import RelativeQuotDescentUniqueness
import RelativeQuotSupportVanishing

/-! # Marked isomorphism classes of relative Quot families -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HilbertQuarter.RelativeQuotRestriction

universe u

set_option backward.isDefEq.respectTransparency false

variable {X T : Scheme.{u}}

/-- A relative Quot family includes the epimorphism from the specified source. -/
structure MarkedRelativeQuotPresentation (f : X ⟶ T) (E : X.Modules) (n : ℕ) where
  target : X.Modules
  hom : E ⟶ target
  epi : Epi hom
  isRelativeFamily : IsRelativeQuotFamily f target n

namespace MarkedRelativeQuotPresentation

variable {f : X ⟶ T} {E : X.Modules} {n : ℕ}

/-- The scheme-theoretic support derived from the annihilator of the target. -/
def supportIdeal (P : MarkedRelativeQuotPresentation f E n) : X.IdealSheafData :=
  letI : P.target.IsQuasicoherent := P.isRelativeFamily.quasiCoherent
  annihilatorIdealSheaf P.target P.isRelativeFamily.finiteSections

/-- An isomorphism of the targets preserves the two markings. -/
def Same (P Q : MarkedRelativeQuotPresentation f E n) : Prop :=
  ∃ a : P.target ≅ Q.target, P.hom ≫ a.hom = Q.hom

/-- A common supporting open detects marked isomorphism of the ambient families. -/
theorem same_of_marked_restriction {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (P Q : MarkedRelativeQuotPresentation f E n)
    (hP : (P.supportIdeal.support : Set X) ⊆ j.opensRange)
    (hQ : (Q.supportIdeal.support : Set X) ⊆ j.opensRange)
    (a : P.target.restrict j ≅ Q.target.restrict j)
    (ha : (Scheme.Modules.restrictFunctor j).map P.hom ≫ a.hom =
      (Scheme.Modules.restrictFunctor j).map Q.hom) : P.Same Q := by
  let C : Set X := (P.supportIdeal.support : Set X) ∪ (Q.supportIdeal.support : Set X)
  have hC : IsClosed C := P.supportIdeal.support.isClosed.union Q.supportIdeal.support.isClosed
  let _ : P.target.IsQuasicoherent := P.isRelativeFamily.quasiCoherent
  let _ : Q.target.IsQuasicoherent := Q.isRelativeFamily.quasiCoherent
  refine markedQuotient_same_of_restrict j E P.target Q.target P.hom Q.hom C hC
    (Set.union_subset hP hQ) ?_ ?_ a ha
  · intro V hV
    exact vanishesOn_compl_annihilatorSupport P.target P.isRelativeFamily.finiteSections V
      (fun x hx h => hV hx (Or.inl h))
  · intro V hV
    exact vanishesOn_compl_annihilatorSupport Q.target Q.isRelativeFamily.finiteSections V
      (fun x hx h => hV hx (Or.inr h))

/-- A marked family is determined by the sections killed by its marked map. -/
theorem same_iff_sectionKernel (P Q : MarkedRelativeQuotPresentation f E n) :
    P.Same Q ↔ ∀ (U : X.Opens) (x : Γ(E, U)), P.hom.app U x = 0 ↔ Q.hom.app U x = 0 := by
  constructor
  · rintro ⟨a, ha⟩ U x
    have h : a.hom.app U (P.hom.app U x) = Q.hom.app U x :=
      congrArg (fun g : E ⟶ Q.target => g.app U x) ha
    rw [← h]
    constructor
    · intro hz
      rw [hz, map_zero]
    · intro hz
      apply (ConcreteCategory.bijective_of_isIso (a.hom.app U)).injective
      rw [hz, map_zero]
  · intro h
    let _ : Epi P.hom := P.epi
    let _ : Epi Q.hom := Q.epi
    exact markedQuotient_iso_of_sectionKernel_iff P.hom Q.hom h

/-- The equivalence relation for marked relative Quot families. -/
def markedSetoid (f : X ⟶ T) (E : X.Modules) (n : ℕ) :
    Setoid (MarkedRelativeQuotPresentation f E n) where
  r := Same
  iseqv := ⟨fun P => ⟨Iso.refl _, Category.comp_id P.hom⟩,
    fun h => by
      obtain ⟨a, ha⟩ := h
      exact ⟨a.symm, by simp only [← ha, Category.assoc, Iso.symm_hom, Iso.hom_inv_id,
        Category.comp_id]⟩,
    fun h₁ h₂ => by
      obtain ⟨a, ha⟩ := h₁
      obtain ⟨b, hb⟩ := h₂
      exact ⟨a ≪≫ b, by rw [Iso.trans_hom, ← Category.assoc, ha, hb]⟩⟩

end MarkedRelativeQuotPresentation

/-- The set of rank-`n` relative Quot families at a fixed test, up to
isomorphisms commuting with the source map. -/
def RelativeQuotClasses (f : X ⟶ T) (E : X.Modules) (n : ℕ) :=
  Quotient (MarkedRelativeQuotPresentation.markedSetoid f E n)

/-- The value of the relative Quot classification on a test over the base.
The source and the family are sheaves on the actual base-changed ambient
scheme. -/
def RelativeQuotValue {S : Scheme.{u}} (q : X ⟶ S) (t : T ⟶ S) (E : X.Modules) (n : ℕ) :=
  RelativeQuotClasses (pullback.fst t q) ((Scheme.Modules.pullback (pullback.snd t q)).obj E) n

namespace MarkedRelativeQuotPresentation

variable {f : X ⟶ T} {E : X.Modules} {n : ℕ}

/-- The class represented by an actual marked family. -/
def classOf (P : MarkedRelativeQuotPresentation f E n) : RelativeQuotClasses f E n :=
  Quotient.mk _ P

/-- Equality of classes is precisely isomorphism preserving the markings. -/
theorem classOf_eq_iff (P Q : MarkedRelativeQuotPresentation f E n) :
    P.classOf = Q.classOf ↔ P.Same Q :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := markedSetoid f E n) h⟩

/-- Equality of classes can be checked on the marked section kernels. -/
theorem classOf_eq_iff_sectionKernel (P Q : MarkedRelativeQuotPresentation f E n) :
    P.classOf = Q.classOf ↔
      ∀ (U : X.Opens) (x : Γ(E, U)), P.hom.app U x = 0 ↔ Q.hom.app U x = 0 :=
  (classOf_eq_iff P Q).trans (same_iff_sectionKernel P Q)

end MarkedRelativeQuotPresentation

namespace RelativeQuotClasses

variable {Y S : Scheme.{u}} {f : X ⟶ T} {g : Y ⟶ S} {E : X.Modules} {n : ℕ}

/-- The annihilator ideal depends only on the marked class. -/
def supportIdeal (P : RelativeQuotClasses f E n) : X.IdealSheafData :=
  Quotient.liftOn P MarkedRelativeQuotPresentation.supportIdeal fun P Q h => by
    change MarkedRelativeQuotPresentation.Same P Q at h
    obtain ⟨a, _⟩ := h
    let _ : P.target.IsQuasicoherent := P.isRelativeFamily.quasiCoherent
    let _ : Q.target.IsQuasicoherent := Q.isRelativeFamily.quasiCoherent
    exact annihilatorIdealSheaf_congr P.isRelativeFamily.finiteSections
      Q.isRelativeFamily.finiteSections a

@[simp]
theorem supportIdeal_classOf (P : MarkedRelativeQuotPresentation f E n) :
    supportIdeal P.classOf = P.supportIdeal :=
  rfl

/-- The canonical closed support of a marked class is finite over the test. -/
theorem finiteSupport (P : RelativeQuotClasses f E n) :
    IsFinite ((supportIdeal P).subschemeι ≫ f) := by
  refine Quotient.inductionOn P ?_
  intro Q
  exact Q.isRelativeFamily.finiteSupport

private def pullbackPresentation (j : Y ⟶ X)
    (preserves : ∀ {M : X.Modules}, IsRelativeQuotFamily f M n →
      IsRelativeQuotFamily g ((Scheme.Modules.pullback j).obj M) n)
    (P : MarkedRelativeQuotPresentation f E n) :
    MarkedRelativeQuotPresentation g ((Scheme.Modules.pullback j).obj E) n where
  target := (Scheme.Modules.pullback j).obj P.target
  hom := (Scheme.Modules.pullback j).map P.hom
  epi := by
    let _ : Epi P.hom := P.epi
    exact (Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pullbackPushforwardAdjunction j)).preserves P.hom
  isRelativeFamily := preserves P.isRelativeFamily

/-- Pullback of a marked epimorphism defines a map on classes whenever the
pullback preserves the relative family conditions. -/
def pullbackMap (j : Y ⟶ X)
    (preserves : ∀ {M : X.Modules}, IsRelativeQuotFamily f M n →
      IsRelativeQuotFamily g ((Scheme.Modules.pullback j).obj M) n)
    (P : RelativeQuotClasses f E n) :
    RelativeQuotClasses g ((Scheme.Modules.pullback j).obj E) n :=
  Quotient.liftOn P (fun p => (pullbackPresentation j preserves p).classOf) fun p q h => by
    change MarkedRelativeQuotPresentation.Same p q at h
    obtain ⟨a, ha⟩ := h
    apply (MarkedRelativeQuotPresentation.classOf_eq_iff _ _).mpr
    let F := Scheme.Modules.pullback j
    refine ⟨F.mapIso a, ?_⟩
    change F.map p.hom ≫ F.map a.hom = F.map q.hom
    rw [← F.map_comp, ha]

end RelativeQuotClasses

end HilbertQuarter.RelativeQuotRestriction
