import WeightSlices

/-!
# The interpolation bound for an arbitrary sum of monomial pieces

The selected terms are a quotient of the full successor ideal in each
piece. Pullback along one joint projection retains subspaces mixing
distinct pieces or distinct generator positions.
-/
noncomputable section
namespace HilbertQuarter.Sample
open Branch Invariant Plucker Matrix
variable {J U B F K : Type} [Field F] [Field K] [Algebra K F]
  [Fintype U] [DecidableEq U] [DecidableEq J] [Fintype B]
  {a : B → Term J U} {s : Finset (Term J U)}

theorem project (hi : Function.Injective a) (hc : Convex a)
    (hs : ∀ b ∈ s, Hits a b.1 b.2) (f : B → s) (hf : ∀ x, (f x).val = a x)
    (u : U) (v : s → F) :
    edges F a u *ᵥ (v ∘ f) = (edges F (fun b : s => b.val) u *ᵥ v) ∘ f := by
  have hinj : Function.Injective f := fun i j h =>
    hi ((hf i).symm.trans ((congrArg Subtype.val h).trans (hf j)))
  funext y
  apply Fintype.sum_of_injective f hinj
  · intro b hb
    have hn : (f y).val ≠ next b.val u := by
      intro e
      rw [hf] at e
      have he : (a y).1 = b.val.1 := by rw [e]; rfl
      have hle : b.val.2 ≤ (a y).2 := by rw [e]; exact le_raise _ _
      obtain ⟨x,hx⟩ := hc _ _ (hs _ b.property) y he hle
      exact hb ⟨x,Subtype.ext ((hf x).trans hx)⟩
    simp [edges,hn]
  · intro x
    simp [edges,hf]

variable [DecidableEq B]

theorem quotient_bound (hi : Function.Injective a) (hc : Convex a)
    (hs : ∀ b ∈ s, Hits a b.1 b.2) (ha : ∀ x, a x ∈ s)
    {d : Cardinal} (h : Bound (edges K (fun b : s => b.val)) d) :
    Bound (edges K a) d := by
  intro L _ _ W hw
  let f := fun x => (⟨a x,ha x⟩ : s)
  have hinj : Function.Injective f := fun _ _ e => hi (congrArg Subtype.val e)
  let T := LinearMap.funLeft L L f
  let V := W.comap T
  have hv : Kept (Invariant.extend (edges K (fun b : s => b.val)) L) V := by
    intro u v hh
    have he := hw u (T v) hh
    rw [Invariant.extend,map_edges] at he ⊢
    change edges L a u *ᵥ (v ∘ f) ∈ W at he
    rw [project hi hc hs f (fun _ => rfl)] at he
    exact he
  refine le_trans ?_ (h L V hv)
  apply rational_cost
  have hm := (over K V).map T (fun _ _ => rfl)
  rwa [show V.map T = W from Submodule.map_comap_eq_of_surjective
    (LinearMap.funLeft_surjective_of_injective L L f hinj) W] at hm

variable [Fintype J] {H m : J → ℕ} {w : J → U → ℕ}
  {σ : Keys m → Slope} {side : Keys m → Bool}

theorem pieces (K : Type) [Field K] [Infinite K]
    (hi : Function.Injective a) (hc : Convex a) (hp : ∀ j i, 0 < w j i)
    (hf : Fits a w H) (hm : Capacity a w H m)
    (hw : ∀ i, Allowed (weights w m i) (σ i) (side i)) :
    Bound (edges K a) ↑(total σ side / 2) := by
  obtain ⟨s,hs⟩ := ideal a hp H
  apply quotient_bound hi hc (s := s) (fun b hb => ((hs b).mp hb).1)
    (fun x => (hs _).mpr ⟨⟨x,rfl,le_rfl⟩,hf x⟩)
  exact successor_bound K hw (count hm hs) (close hs)

end HilbertQuarter.Sample
