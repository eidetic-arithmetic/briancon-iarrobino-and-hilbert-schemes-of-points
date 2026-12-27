import Standard
namespace HilbertQuarter.Relations
open Jets
variable {T I K : Type} [Lean.Grind.Field K]
variable (L : Layout T I) (f : Entry L → K)

theorem sum_zero {A : Type} (l : List A) (h : A → K) (hz : ∀ a ∈ l, h a = 0) :
    sum (l.map h) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,sum,hz a (by simp), ih (fun x hx => hz x (by simp [hx]))]
    grind

theorem lookup (x : Col L) (g : Col L → K) (l : List (Col L)) (h : l.Nodup)
    (hx : x ∈ l) : sum (l.map fun s => nf L f x.val s * g s) = g x := by
  classical
  have ne (s : Col L) (hh : x ≠ s) : nf L f x.val s * g s = 0 := by
    have ht : x.val ≠ s.val := fun e => hh (Subtype.ext e)
    unfold nf
    rw [dite_eq_left x.property,ite_eq_right ht]; grind
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,sum]
    by_cases ha : x = a
    · subst a
      rw [sum_zero l _ (fun s hs => ne s (by intro eq; subst s; exact h.1 hs))]
      unfold nf
      rw [dite_eq_left x.property,ite_eq_left rfl]; grind
    · rw [ne a ha,ih h.2 ((List.mem_cons.mp hx).resolve_left ha)]
      grind

theorem step_eq (ok : compatible L f) (unique : L.basis.Nodup)
    (full : ∀ x, x ∈ L.basis) (x : T) (i : I) (c : Col L) :
    nf L f (L.step i x) c =
      sum (L.basis.map fun s => nf L f x s * nf L f (L.step i s.val) c) := by
  classical
  by_cases h : L.std x
  · exact (lookup L f ⟨x,h⟩ (fun s => nf L f (L.step i s.val) c) _ unique (full _)).symm
  · have eq (s : Col L) : nf L f x s = f (⟨x,h⟩,s) := by simp [nf,h]
    simp only [eq]
    exact ok ⟨x,h⟩ i c

noncomputable def value (p : List (K × T)) (c : Col L) :=
  sum (p.map fun v => v.1 * nf L f v.2 c)

def shift (i : I) (p : List (K × T)) := p.map fun v => (v.1,L.step i v.2)

theorem lin {A : Type} (l : List A) (x : K) (f g : A → K) :
    sum (l.map fun s => x*f s + g s) = x*sum (l.map f) + sum (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil,sum]; grind
  | cons a l ih =>
    simp only [List.map_cons,sum,ih]
    grind

theorem transform (ok : compatible L f) (unique : L.basis.Nodup)
    (full : ∀ x, x ∈ L.basis) (p : List (K × T)) (i : I) (c : Col L) :
    value L f (shift L i p) c =
      sum (L.basis.map fun s => value L f p s * nf L f (L.step i s.val) c) := by
  induction p with
  | nil =>
    change 0 = _
    symm
    apply zero_sum
    intro x
    simp only [value,List.map_nil,sum]
    grind
  | cons v p ih =>
    change v.1 * nf L f (L.step i v.2) c + value L f (shift L i p) c = _
    rw [step_eq L f ok unique full,ih,← lin]
    congr 2
    funext s
    change _ = (v.1 * nf L f v.2 s + value L f p s) * _
    grind

theorem kernel_stable (ok : compatible L f) (unique : L.basis.Nodup)
    (full : ∀ x, x ∈ L.basis) (p : List (K × T)) (h : ∀ c, value L f p c = 0)
    (i : I) (c : Col L) : value L f (shift L i p) c = 0 := by
  rw [transform L f ok unique full]
  apply zero_sum
  intro x
  rw [h]
  grind
end HilbertQuarter.Relations
