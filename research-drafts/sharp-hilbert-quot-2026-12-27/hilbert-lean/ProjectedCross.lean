import CrossTail

/-!
# The pair estimate for a projected branch

Projection changes the source module. The extra zero tail is chosen
before the projection, and the bound does not depend on its length.
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {F : Type} [Field F] {N M a b d e m h : ℕ} {c f u v : F}
  {A : Submodule F (Str F N)}

theorem restricted_cross (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hc : c ≠ 0) (hf : f ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (sep : a*e = d*b → c^d*v^a ≠ u^a*f^d)
    (hx : Fixed (scaled N a c) A) (hs : Fixed (scaled N d u) A)
    (hh : ∀ x, (scaled N a c ^ h) x ∈ A) (hl : h + min (a*e) (d*b) ≤ m) (hm : M = m*b) :
    finrank F (common A (scaled N a c) (scaled N d u) (scaled M b f) (scaled M e v)) ≤
      min (a*e) (d*b) := by
  let X := scaled N a c
  let U := scaled N d u
  let Y := scaled M b f
  let D := scaled M e v
  let H := intertwine ⊤ X Y
  let R : (Str F N →ₗ[F] Str F M) →ₗ[F] (A →ₗ[F] Str F M) := restrictTo A
  let S := bracket U D
  let T := bracket (inside U A hs) D
  have hS (Z) (hz : Z ∈ H) : S Z ∈ H :=
    bracket_preserves (scaled_comm _ _ _ _ _) (scaled_comm _ _ _ _ _) (fun _ _ => trivial) hz
  have hR (Z) (_ : Z ∈ H) : R (S Z) = T (R Z) := rfl
  have hE : common A X U Y D ≤ H.map R ⊓ LinearMap.ker T := by
    rintro _ ⟨Z,⟨hz,ht⟩,rfl⟩
    have hz' := deep_zero hb hc hf hu hv sep hx hs hz ht hh hl
    obtain ⟨Z',he,hZ⟩ := extend hb hf hm hx hz hz'
    refine ⟨⟨Z',he,LinearMap.ext fun x => hZ _ x.property⟩,LinearMap.mem_ker.mpr ?_⟩
    exact LinearMap.ext fun x => ht _ x.property
  have h₂ : H ⊓ LinearMap.ker S ≤ two N M a b d e c f u v := by
    intro Z hz
    exact ⟨hz.1,fun x _ => LinearMap.congr_fun (show S Z = 0 from hz.2) x⟩
  exact (Submodule.finrank_mono hE).trans ((LinearIndex.quotient H R S T hS hR).trans
    ((Submodule.finrank_mono h₂).trans (cross N M ha hd hc hf hu hv sep)))

end HilbertQuarter.Branch
