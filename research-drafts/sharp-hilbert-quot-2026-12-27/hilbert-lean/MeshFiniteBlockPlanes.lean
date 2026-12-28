import MeshFiniteBlockRay
import MeshFiniteBlockInitial

/-! # Quotient modules from the retained highest-layer planes -/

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

/-- The retained layer embedded in the extended module as a field-linear map. -/
def retainedInclusion : Top (F := F) block exp hd p i i' hi hd₀ hexp k →ₗ[F]
    Base (F := F) block exp hd p i i' hi hd₀ hexp k t := by
  let H := (HighestBlockLayer (F := F) block exp hd k).restrictScalars F
  let f := H.subtype.comp (Top (F := F) block exp hd p i i' hi hd₀ hexp k).subtype
  let M := (ExtendedBlockRay (F := F) block exp hd p i i' hi hd₀ hexp
    (k+1) (k+d) t (by omega)).restrictScalars F
  exact (f.prod 0).codRestrict M (fun z =>
    (retainedBlockTopInclusion block exp hd p i i' hi hd₀ hexp k t z).property)

omit [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
theorem retainedInclusion_apply (z : Top (F := F) block exp hd p i i' hi hd₀ hexp k) :
    retainedInclusion block exp hd p i i' hi hd₀ hexp k t z =
      retainedBlockTopInclusion block exp hd p i i' hi hd₀ hexp k t z := rfl

omit [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
theorem retainedInclusion_injective :
    Function.Injective (retainedInclusion (F := F) block exp hd p i i' hi hd₀ hexp k t) := by
  intro z w h
  apply retainedBlockTopInclusion_injective block exp hd p i i' hi hd₀ hexp k t
  simpa only [retainedInclusion_apply] using h

omit [Fintype B] [DecidableEq J] [DecidableEq B] in
/-- The extended block module is finite-dimensional over the ground field. -/
theorem finiteExtendedBlock :
    Module.Finite F (Base (F := F) block exp hd p i i' hi hd₀ hexp k t) := by
  let _ := blockJet_finite (F := F) block exp hd (k+1)
  let _ := paddingRay_finite (F := F) i (k+d+t)
  change Module.Finite F ((ExtendedBlockRay (F := F) block exp hd p i i' hi hd₀ hexp
    (k+1) (k+d) t (by omega)).restrictScalars F)
  infer_instance

omit [Fintype B] [DecidableEq J] [DecidableEq B] in
/-- The retained highest layer is finite-dimensional by its embedding into
the extended block module. -/
theorem finiteRetainedBlockTop :
    Module.Finite F (Top (F := F) block exp hd p i i' hi hd₀ hexp k) := by
  let _ := finiteExtendedBlock (F := F) block exp hd p i i' hi hd₀ hexp k 0
  exact Module.Finite.of_injective (retainedInclusion block exp hd p i i' hi hd₀ hexp k 0)
    (retainedInclusion_injective block exp hd p i i' hi hd₀ hexp k 0)

variable (G : Submodule F (Top (F := F) block exp hd p i i' hi hd₀ hexp k))

/-- A field-linear plane in the retained highest layer is an
actual polynomial relation submodule of the extended presentation. -/
def retainedPlaneRelations :
    Submodule R₀ (Base (F := F) block exp hd p i i' hi hd₀ hexp k t) where
  carrier := G.map (retainedInclusion block exp hd p i i' hi hd₀ hexp k t)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' f _ h := by
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp h
    refine ⟨constantCoeff f • z, G.smul_mem _ hz, ?_⟩
    rw [map_smul]
    have hf : f - C (constantCoeff f) ∈ 𝔪₀ := by
      rw [← pow_one 𝔪₀, mem_pow_idealOfVars_iff']
      intro a ha
      have he := (Finsupp.degree_eq_zero_iff a).mp (Nat.lt_one_iff.mp ha)
      subst a
      simp [constantCoeff_eq]
    have hz := retainedBlockTopInclusion_annihilated block exp hd p i i' hi hd₀ hexp k t
      (f - C (constantCoeff f)) hf z
    let x := retainedBlockTopInclusion block exp hd p i i' hi hd₀ hexp k t z
    have hz' : f • x = C (constantCoeff f) • x :=
      sub_eq_zero.mp ((sub_smul f (C (constantCoeff f)) x).symm.trans hz)
    simp only [retainedInclusion_apply]
    change constantCoeff f • x = f • x
    rw [hz', ← MvPolynomial.algebraMap_eq]
    apply Subtype.ext
    exact (IsScalarTower.algebraMap_smul R₀ (constantCoeff f) x.val).symm

/-- The actual module after imposing a plane of highest-layer relations. -/
abbrev RetainedPlaneQuotient := Base (F := F) block exp hd p i i' hi hd₀ hexp k t ⧸
  retainedPlaneRelations block exp hd p i i' hi hd₀ hexp k t G

def retainedPlanePresentation :
    (J → R₀) →ₗ[R₀] RetainedPlaneQuotient block exp hd p i i' hi hd₀ hexp k t G :=
  (retainedPlaneRelations block exp hd p i i' hi hd₀ hexp k t G).mkQ.comp
    (extendedBlockPresentation block exp hd p i i' hi hd₀ hexp (k+1) (k+d) t (by omega))

omit [Fintype J] [Fintype B] [DecidableEq B] in
theorem retainedPlanePresentation_surjective :
    Function.Surjective (retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t G) :=
  (Submodule.mkQ_surjective _).comp
    (extendedBlockPresentation_surjective block exp hd p i i' hi hd₀ hexp (k+1) (k+d) t (by omega))

def retainedPlaneFirstLayer (hk : 1 ≤ k) :
    RetainedPlaneQuotient block exp hd p i i' hi hd₀ hexp k t G →ₗ[R₀]
      BlockJetQuotient (F := F) block exp hd 1 :=
  (retainedPlaneRelations block exp hd p i i' hi hd₀ hexp k t G).liftQ
    (extendedBlockFirstLayer block exp hd p i i' hi hd₀ hexp k t) (by
      intro x hx
      change x ∈ G.map (retainedInclusion block exp hd p i i' hi hd₀ hexp k t) at hx
      obtain ⟨z, _, rfl⟩ := Submodule.mem_map.mp hx
      rw [LinearMap.mem_ker, retainedInclusion_apply]
      exact extendedBlockFirstLayer_kills_retained block exp hd p i i' hi hd₀ hexp k t hk z)

omit [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
theorem retainedPlaneFirstLayer_presentation (hk : 1 ≤ k) (v : J → R₀) :
    retainedPlaneFirstLayer block exp hd p i i' hi hd₀ hexp k t G hk
      (retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t G v) =
      blockJetQuotientMap block exp hd 1 v :=
  extendedBlockFirstLayer_presentation block exp hd p i i' hi hd₀ hexp k t v

omit [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
theorem retainedPlaneFirstLayer_surjective (hk : 1 ≤ k) :
    Function.Surjective (retainedPlaneFirstLayer block exp hd p i i' hi hd₀ hexp k t G hk) := by
  intro x
  obtain ⟨v, hv⟩ := blockJetQuotientMap_surjective block exp hd 1 x
  exact ⟨retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t G v, hv⟩

omit [Fintype B] in
/-- Every retained plane gives a punctual quotient with a free depth-`d`
jet and no scalar depth-`d+1` jet quotient. -/
theorem retainedPlane_first_failure (hk : 1 ≤ k)
    (hunique : ∀ j j', block j = block j' → exp j = exp j' → j = j') :
    (∃ q : RetainedPlaneQuotient block exp hd p i i' hi hd₀ hexp k t G →ₗ[R₀]
      (J → JetAlgebra F U d), Function.Surjective q) ∧
    ∀ q : RetainedPlaneQuotient block exp hd p i i' hi hd₀ hexp k t G →ₗ[R₀]
      JetAlgebra F U (d+1), ¬ Function.Surjective q := by
  obtain ⟨f,hf⟩ := blockFirstLayer_free (F := F) block exp hd
  refine ⟨⟨f.comp (retainedPlaneFirstLayer block exp hd p i i' hi hd₀ hexp k t G hk),
    hf.comp (retainedPlaneFirstLayer_surjective block exp hd p i i' hi hd₀ hexp k t G hk)⟩, ?_⟩
  intro q
  let f := retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t G
  refine jet_block_no_surjection block exp f
    (retainedPlanePresentation_surjective block exp hd p i i' hi hd₀ hexp k t G) hd hunique ?_ q
  intro b
  change (retainedPlaneRelations block exp hd p i i' hi hd₀ hexp k t G).mkQ
    (extendedBlockPresentation block exp hd p i i' hi hd₀ hexp (k+1) (k+d) t (by omega)
      (jetBlockRelation block exp b)) = 0
  rw [extendedBlockPresentation_relation, map_zero]

/-- The family retains the same minimum number of independent initial
relations after adding any allowed highest-layer plane. -/
theorem retainedPlane_initial_minimum (hk : 1 ≤ k)
    (hunique : ∀ j j', block j = block j' → exp j = exp j' → j = j')
    (hB : 0 < Fintype.card (FirstLayer U d))
    (hcard : Fintype.card B = Fintype.card J ⌈/⌉ Fintype.card (FirstLayer U d)) :
    finrank F (firstRelationSpace d
      (LinearMap.ker (retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t G))) =
      Fintype.card B := by
  let q := retainedPlanePresentation block exp hd p i i' hi hd₀ hexp k t G
  have hs := retainedPlanePresentation_surjective block exp hd p i i' hi hd₀ hexp k t G
  have hcompat : LinearMap.ker q ≤ LinearMap.ker (blockJetQuotientMap (F := F) block exp hd 1) := by
    intro v hv
    rw [LinearMap.mem_ker, ← retainedPlaneFirstLayer_presentation block exp hd p i i' hi hd₀ hexp k t G hk,
      show q v = 0 from hv, map_zero]
  refine blockFirstLayer_finrank_eq_of_compatible block exp hd _ hcompat ?_ hB hcard
  intro f hf
  let E := q.quotKerEquivOfSurjective hs
  exact (retainedPlane_first_failure block exp hd p i i' hi hd₀ hexp k t G hk hunique).2
    (f.comp E.symm.toLinearMap) (hf.comp E.symm.surjective)

omit [Fintype B] [DecidableEq J] [DecidableEq B] in
/-- Imposing a retained plane removes exactly its dimension from the
length of the extended block module. -/
theorem retainedPlane_length :
    finrank F (RetainedPlaneQuotient block exp hd p i i' hi hd₀ hexp k t G) + finrank F G =
      finrank F (Base (F := F) block exp hd p i i' hi hd₀ hexp k t) := by
  let _ := finiteExtendedBlock (F := F) block exp hd p i i' hi hd₀ hexp k t
  let S := retainedPlaneRelations block exp hd p i i' hi hd₀ hexp k t G
  have h := (S.restrictScalars F).finrank_quotient_add_finrank
  rw [(Submodule.Quotient.restrictScalarsEquiv F S).finrank_eq] at h
  let f := retainedInclusion (F := F) block exp hd p i i' hi hd₀ hexp k t
  have hf : Function.Injective f :=
    retainedInclusion_injective block exp hd p i i' hi hd₀ hexp k t
  change finrank F (RetainedPlaneQuotient block exp hd p i i' hi hd₀ hexp k t G) +
    finrank F (G.map f) = _ at h
  rw [← (Submodule.equivMapOfInjective f hf G).finrank_eq] at h
  exact h

omit [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B] in
/-- The quotient by any retained plane remains supported at the origin. -/
theorem retainedPlane_annihilated (f : R₀) (hf : f ∈ 𝔪₀^(max (k+1+d) (1+(k+d+t))))
    (x : RetainedPlaneQuotient block exp hd p i i' hi hd₀ hexp k t G) : f • x = 0 := by
  let S := retainedPlaneRelations block exp hd p i i' hi hd₀ hexp k t G
  obtain ⟨y, rfl⟩ := S.mkQ_surjective x
  change f • S.mkQ y = 0
  rw [← map_smul, extendedBlockRay_annihilated block exp hd p i i' hi hd₀ hexp (k+1) (k+d) t
    (by omega) f hf y, map_zero]

omit [Fintype J] [Fintype B] [DecidableEq B] in
/-- A retained plane is recoverable from the kernel in the original free
polynomial module. -/
theorem retainedPlane_kernel_injective :
    Function.Injective (fun G => LinearMap.ker (retainedPlanePresentation
      (F := F) block exp hd p i i' hi hd₀ hexp k t G)) := by
  intro G₁ G₂ h
  let e := extendedBlockPresentation (F := F) block exp hd p i i' hi hd₀ hexp (k+1) (k+d) t (by omega)
  have he : Function.Surjective e :=
    extendedBlockPresentation_surjective block exp hd p i i' hi hd₀ hexp (k+1) (k+d) t (by omega)
  let S₁ := retainedPlaneRelations (F := F) block exp hd p i i' hi hd₀ hexp k t G₁
  let S₂ := retainedPlaneRelations (F := F) block exp hd p i i' hi hd₀ hexp k t G₂
  change LinearMap.ker (S₁.mkQ.comp e) = LinearMap.ker (S₂.mkQ.comp e) at h
  rw [LinearMap.ker_comp, LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.ker_mkQ] at h
  have hS : S₁ = S₂ := Submodule.comap_injective_of_surjective he h
  have hG := congrArg (Submodule.restrictScalars F) hS
  let f := retainedInclusion (F := F) block exp hd p i i' hi hd₀ hexp k t
  change G₁.map f = G₂.map f at hG
  exact Submodule.map_injective_of_injective
    (retainedInclusion_injective block exp hd p i i' hi hd₀ hexp k t) hG

end HilbertQuarter.Box
