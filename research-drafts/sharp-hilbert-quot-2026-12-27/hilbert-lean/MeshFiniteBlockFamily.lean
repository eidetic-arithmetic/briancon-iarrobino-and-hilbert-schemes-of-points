import MeshFiniteBlockPlanes

/-! # Families of quotient kernels from retained highest-layer planes -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.Box

open MvPolynomial Module

variable {F U J B : Type} [Field F] [Fintype U] [DecidableEq U]
  [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]
local notation "R₀" => MvPolynomial U F
local notation "𝔪₀" => idealOfVars U F

variable (block : J → B) (exp : J → U →₀ ℕ)
  {d : ℕ} (hd : ∀ j, (exp j).degree = d) (p : J) (i i' : U)
  (hi : i' ≠ i) (hd₀ : 0 < d) (hexp : exp p = Finsupp.single i' d)
  (k t : ℕ)

private abbrev Top := (RetainedBlockTop (F := F) block exp hd p i i' hi hd₀ hexp k).restrictScalars F
private abbrev Base := ExtendedBlockRay (F := F) block exp hd p i i' hi hd₀ hexp (k+1) (k+d) t (by omega)

private theorem graphOfDimension {H : Type} [AddCommGroup H] [Module F H] [Module.Finite F H]
    {a : ℕ} (ha : a ≤ finrank F H) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V),
      finrank F V = a*(finrank F H-a) ∧
      ∃ G : V → Submodule F H, Function.Injective G ∧ ∀ x, finrank F (G x) = a := by
  let b := finBasis F H
  let W := Submodule.span F (Set.range (fun j : Fin a => b (Fin.castLE ha j)))
  have hW : finrank F W = a :=
    (finrank_span_eq_card (b.linearIndependent.comp (Fin.castLE ha) (Fin.castLE_injective ha))).trans
      (Fintype.card_fin _)
  obtain ⟨V,hV,hmodule,hdim,G,hinj,hG⟩ := subspace_graph_parameters (le_top : W ≤ ⊤) hW
  rw [finrank_top] at hdim
  exact ⟨V,hV,hmodule,hdim,G,hinj,fun x => (hG x).2⟩

set_option maxHeartbeats 600000 in
/-- Standard graph coordinates parameterize distinct punctual quotients
at the minimum first relation rank, with both jet conclusions. -/
theorem retainedPlane_parameter_family {a n : ℕ} (hk : 1 ≤ k)
    (hunique : ∀ j j', block j = block j' → exp j = exp j' → j = j')
    (hB : 0 < Fintype.card (FirstLayer U d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer U d))
    (ha : a ≤ finrank F (Top (F := F) block exp hd p i i' hi hd₀ hexp k))
    (hn : n+a = finrank F (Base (F := F) block exp hd p i i' hi hd₀ hexp k t)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V),
      finrank F V = a*(finrank F (Top (F := F) block exp hd p i i' hi hd₀ hexp k)-a) ∧
      ∃ I : V → Submodule R₀ (J → R₀), Function.Injective I ∧ ∀ x,
        finrank F ((J → R₀) ⧸ I x) = n ∧
        finrank F (firstRelationSpace d (I x)) = Fintype.card B ∧
        (∃ q : ((J → R₀) ⧸ I x) →ₗ[R₀] (J → JetAlgebra F U d), Function.Surjective q) ∧
        (∀ q : ((J → R₀) ⧸ I x) →ₗ[R₀] JetAlgebra F U (d+1), ¬ Function.Surjective q) ∧
        ∀ f ∈ 𝔪₀^(max (k+1+d) (1+(k+d+t))), ∀ z : (J → R₀) ⧸ I x, f • z = 0 := by
  let H : Type := Top (F := F) block exp hd p i i' hi hd₀ hexp k
  let _ : Module.Finite F H := finiteRetainedBlockTop (F := F) block exp hd p i i' hi hd₀ hexp k
  have ha' : a ≤ finrank F H := ha
  have hGraph := graphOfDimension (F := F) (H := H) ha'
  obtain ⟨V, hAdd, hScalar, hdim, G, hinj, hG⟩ := hGraph
  let _ := hAdd
  let _ := hScalar
  let I (v : V) := LinearMap.ker (retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t (G v))
  refine ⟨V, hAdd, hScalar, hdim, I,
    (retainedPlane_kernel_injective block exp hd p i i' hi hd₀ hexp k t).comp hinj, ?_⟩
  intro x
  let f := retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t (G x)
  let E := f.quotKerEquivOfSurjective
    (retainedPlanePresentation_surjective block exp hd p i i' hi hd₀ hexp k t (G x))
  have hlen := retainedPlane_length block exp hd p i i' hi hd₀ hexp k t (G x)
  rw [hG x, ← hn] at hlen
  obtain ⟨⟨q, hq⟩, hfail⟩ := retainedPlane_first_failure block exp hd p i i' hi hd₀ hexp
    k t (G x) hk hunique
  refine ⟨(E.restrictScalars F).finrank_eq.trans (Nat.add_right_cancel hlen),
    retainedPlane_initial_minimum block exp hd p i i' hi hd₀ hexp k t (G x) hk hunique hB hcard,
    ⟨q.comp E.toLinearMap, hq.comp E.surjective⟩, ?_, ?_⟩
  · intro q hq
    exact hfail (q.comp E.symm.toLinearMap) (hq.comp E.symm.surjective)
  · intro f hf z
    apply E.injective
    rw [map_smul, map_zero, retainedPlane_annihilated block exp hd p i i' hi hd₀ hexp k t (G x) f hf]

end HilbertQuarter.Box
