import Std

/-!
Sparse interval construction. A subspace is represented by its membership predicate.
The span is taken as an intersection. No finiteness or field hypothesis is needed
for this part. Use the endomorphisms of scalar multiplication and the variables
as the operators. Including the empty word in the annihilator is essential.
-/
namespace HilbertQuarter.Sandwich
variable {V I J : Type} [Add V] [Zero V]
def Stable (T : I → V → V) (U : V → Prop) : Prop :=
  U 0 ∧ (∀ x y, U x → U y → U (x+y)) ∧ ∀ i x, U x → U (T i x)

def lower (T : I → V → V) (L : V → Prop) (x : V) : Prop :=
  ∀ U : V → Prop, Stable T U → (∀ z, L z → U z) → U x

def run (T : I → V → V) (w : List I) (x : V) : V :=
  w.foldl (fun y i => T i y) x

def upper (T : I → V → V) (K : J → V → Prop) (x : V) : Prop :=
  ∀ w j, K j (run T w x)

theorem lower_stable (T : I → V → V) (L : V → Prop) : Stable T (lower T L) :=
  ⟨fun _ h _ => h.1,
   fun x y hx hy U h l => h.2.1 x y (hx U h l) (hy U h l),
   fun i x hx U h l => h.2.2 i x (hx U h l)⟩

theorem run_closed {T : I → V → V} {U : V → Prop} (h : Stable T U)
    (w : List I) (x : V) (hx : U x) : U (run T w x) := by
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih => exact ih (T i x) (h.2.2 i x hx)

theorem upper_stable (T : I → V → V) (K : J → V → Prop)
    (z : ∀ i, T i 0 = 0) (a : ∀ i x y, T i (x+y) = T i x + T i y)
    (kz : ∀ j, K j 0) (ka : ∀ j x y, K j x → K j y → K j (x+y)) :
    Stable T (upper T K) := by
  refine ⟨?_, ?_, fun i x hx w j => hx (i::w) j⟩
  · intro w j
    have hw : run T w 0 = 0 := by
      induction w with
      | nil => rfl
      | cons i w ih =>
        change run T w (T i 0) = 0
        rw [z, ih]
    rw [hw]
    exact kz j
  · intro x y hx hy w j
    have hw : ∀ u v, run T w (u+v) = run T w u + run T w v := by
      induction w with
      | nil => intro u v; rfl
      | cons i w ih =>
        intro u v
        change run T w (T i (u+v)) = run T w (T i u) + run T w (T i v)
        rw [a, ih]
    rw [hw]
    exact ka j _ _ (hx w j) (hy w j)

/-- The entire fiber with fixed lifts and probes is an interval. -/
theorem interval {T : I → V → V} {U : V → Prop} (h : Stable T U)
    (L : V → Prop) (K : J → V → Prop) :
    ((∀ x, L x → U x) ∧ (∀ x, U x → ∀ j, K j x)) ↔
    ((∀ x, lower T L x → U x) ∧ (∀ x, U x → upper T K x)) := by
  constructor
  · rintro ⟨l,k⟩
    exact ⟨fun _ hx => hx U h l, fun x hx w => k _ (run_closed h w x hx)⟩
  · rintro ⟨lo,hi⟩
    exact ⟨fun x hx => lo x (fun _ _ inc => inc x hx), fun x hx => hi x hx []⟩

end HilbertQuarter.Sandwich
