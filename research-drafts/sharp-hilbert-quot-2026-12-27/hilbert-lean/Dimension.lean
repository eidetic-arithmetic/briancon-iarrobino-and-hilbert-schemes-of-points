import Std
namespace HilbertQuarter.Dimension
variable {X : Type}

abbrev Basis (X : Type) := (X → Prop) → Prop
def meets (U S : X → Prop) : Prop := ∃ x, S x ∧ U x
def closure (B : Basis X) (S : X → Prop) (x : X) : Prop :=
  ∀ U, B U → U x → meets U S
def closed (B : Basis X) (S : X → Prop) : Prop :=
  ∀ x, closure B S x → S x
def irreducible (B : Basis X) (S : X → Prop) : Prop :=
  (∃ x, S x) ∧ ∀ U V, B U → B V → meets U S → meets V S →
    ∃ x, S x ∧ U x ∧ V x
def chain (B : Basis X) (d : Nat) : Prop :=
  ∃ C : Nat → X → Prop,
    (∀ i, i ≤ d → closed B (C i) ∧ irreducible B (C i)) ∧
    ∀ i, i < d → (∀ x, C i x → C (i+1) x) ∧ (∃ x, C (i+1) x ∧ ¬ C i x)

theorem dense {B : Basis X} {S : X → Prop} {x : X} (h : S x) :
    closure B S x := fun _ _ hx => ⟨x,h,hx⟩

theorem closure_closed (B : Basis X) (S : X → Prop) : closed B (closure B S) := by
  intro x hx U hU hu
  obtain ⟨y,hy,uy⟩ := hx U hU hu
  exact hy U hU uy

theorem closure_irred {B : Basis X} {S : X → Prop} (h : irreducible B S) :
    irreducible B (closure B S) := by
  obtain ⟨⟨x,hx⟩,hi⟩ := h
  refine ⟨⟨x,dense hx⟩,?_⟩
  rintro U V hU hV ⟨y,hy,uy⟩ ⟨z,hz,vz⟩
  obtain ⟨w,hw,uw,vw⟩ := hi U V hU hV (hy U hU uy) (hz V hV vz)
  exact ⟨w,dense hw,uw,vw⟩

theorem by_images (B : Basis X) (d : Nat) (S : Nat → X → Prop)
    (irr : ∀ i, i ≤ d → irreducible B (S i))
    (inc : ∀ i, i < d → ∀ x, S i x → S (i+1) x)
    (sep : ∀ i, i < d → ∃ U, B U ∧ meets U (S (i+1)) ∧ ¬ meets U (S i)) :
    chain B d := by
  refine ⟨fun i => closure B (S i),fun i hi =>
    ⟨closure_closed _ _,closure_irred (irr i hi)⟩,?_⟩
  intro i hi
  obtain ⟨U,hU,⟨x,hx,ux⟩,miss⟩ := sep i hi
  refine ⟨?_,x,dense hx,fun h => miss (h U hU ux)⟩
  intro y hy V hV vy
  obtain ⟨z,hz,vz⟩ := hy V hV vy
  exact ⟨z,inc i hi z hz,vz⟩
end HilbertQuarter.Dimension
