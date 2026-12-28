import MeshGrassmannianSchemeMap
import MeshFiniteBlockPlanes

/-! # The scheme family of retained planes in the extended block presentation -/

noncomputable section
open scoped Classical TensorProduct
open AlgebraicGeometry CategoryTheory
open MvPolynomial Module

namespace HilbertQuarter.Mesh
open Box ChartRing Monomial PolyModule QuotScheme
attribute [local instance] varType

variable {K J B : Type} [Field K] [Fintype J] [DecidableEq J] [DecidableEq B]
    [Fintype B] {m d : ℕ} (block : J → B) (exp : J → Var m →₀ ℕ)
    (hd : ∀ j, (exp j).degree = d) (p₀ : J) (i i' : Var m)
    (hi : i' ≠ i) (hd₀ : 0 < d) (h₀ : exp p₀ = Finsupp.single i' d)

local notation "R" => Pol K m

omit [DecidableEq B] [Fintype B] in
/-- The reserved-ray block presentation produces a scheme family on the
entire Grassmannian of relation planes in the retained top layer. -/
theorem finiteBlock_grassmannian_map (k t a : ℕ)
    (ha : a ≤ finrank K
      ((RetainedBlockTop (F := K) block exp hd p₀ i i' hi hd₀ h₀ k).restrictScalars K)) :
    let H := (RetainedBlockTop (F := K) block exp hd p₀ i i' hi hd₀ h₀ k).restrictScalars K
    let M := ExtendedBlockRay (F := K) block exp hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
    let b := finrank K H
    let cap := max (k+1+d) (1+(k+d+t))
    let J₀ := (idealOfVars (Var m) K)^cap
    let D := presentedConditions (e := Fintype.card J) (n := finrank K M-a) J₀
    ∃ f : grassmannianScheme K b (b-a) ⟶ D.cutScheme,
      f ≫ D.cutBase = grassmannianBase K b (b-a) ∧ Mono f := by
  let H : Type := (RetainedBlockTop (F := K) block exp hd p₀ i i' hi hd₀ h₀ k).restrictScalars K
  let M : Type := ExtendedBlockRay (F := K) block exp hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  let _ : Module.Finite K H := finiteRetainedBlockTop (F := K) block exp hd p₀ i i' hi hd₀ h₀ k
  let _ : Module.Finite K M := finiteExtendedBlock (F := K) block exp hd p₀ i i' hi hd₀ h₀ k t
  let b := finrank K H
  let cap := max (k+1+d) (1+(k+d+t))
  let J₀ := (idealOfVars (Var m) K)^cap
  let π := extendedBlockPresentation (F := K) block exp hd p₀ i i' hi hd₀ h₀ (k+1) (k+d) t (by omega)
  let E := Fintype.equivFin J
  let reindex : (Fin (Fintype.card J) → R) →ₗ[R] (J → R) :=
    LinearMap.pi fun j => LinearMap.proj (E j)
  let π' := π.comp reindex
  have hπ' : Function.Surjective π' := by
    change Function.Surjective (π ∘ reindex)
    apply Function.Surjective.comp
    · exact extendedBlockPresentation_surjective (F := K) block exp hd p₀ i i' hi hd₀ h₀
        (k+1) (k+d) t (by omega)
    · intro w
      refine ⟨w ∘ E.symm, ?_⟩
      funext j
      exact congrArg w (E.symm_apply_apply j)
  let ι := retainedInclusion (F := K) block exp hd p₀ i i' hi hd₀ h₀ k t
  let _ : Module.Free K H := Module.Free.of_basis (Basis.ofVectorSpace K H)
  let χ : (Fin b → K) ≃ₗ[K] H := (finBasis K H).equivFun.symm
  let ι' := ι.comp χ.toLinearMap
  have hι : Function.Injective ι :=
    retainedInclusion_injective block exp hd p₀ i i' hi hd₀ h₀ k t
  have hι' : Function.Injective ι' := hι.comp χ.injective
  have hzero (j : Var m) : (moduleCoordinates K M m j).comp ι' = 0 := by
    apply LinearMap.ext
    intro z
    change (X j : R) • ι (χ z) = 0
    rw [retainedInclusion_apply]
    exact retainedBlockTopInclusion_coord (F := K) block exp hd p₀ i i' hi hd₀ h₀ k t j (χ z)
  have hJ₀ (z : R) (hz : z ∈ J₀) (v : M) : z • v = 0 :=
    extendedBlockRay_annihilated (F := K) block exp hd p₀ i i' hi hd₀ h₀
      (k+1) (k+d) t (by omega) z hz v
  have hrank : finrank K (Fin b → K) = b := by rw [finrank_pi, Fintype.card_fin]
  have hc : b ≤ finrank K M := LinearMap.finrank_le_finrank_of_injective hι
  have hn : (b-a) + (finrank K M - finrank K (Fin b → K)) = finrank K M-a := by
    rw [hrank]
    change a ≤ b at ha
    omega
  have hm := grassmannianSocleFamilyMap_over (q := b-a) ι' hι' hzero π' hπ' J₀ hJ₀
  have hfam :
      let D := presentedConditions (e := Fintype.card J)
        (n := (b-a) + (finrank K M - finrank K (Fin b → K))) J₀
      ∃ g : grassmannianScheme K b (b-a) ⟶ D.cutScheme,
        g ≫ D.cutBase = grassmannianBase K b (b-a) ∧ Mono g :=
    ⟨_, hm, grassmannianSocleFamilyMap_mono (q := b-a) ι' hι' hzero π' hπ' J₀ hJ₀⟩
  dsimp only at hfam
  rw [hn] at hfam
  exact hfam

end HilbertQuarter.Mesh
