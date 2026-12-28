import JetBlockQuotient

/-! # Change of coefficients for truncated block presentations -/

noncomputable section
namespace HilbertQuarter.Box
open MvPolynomial Module

variable {K F U J B : Type} [Field K] [Field F] [Algebra K F]

local notation "R₀" => MvPolynomial U K
local notation "R₁" => MvPolynomial U F
local notation "σ" => (MvPolynomial.map (σ := U) (algebraMap K F))

private theorem map_mem_jetPower (k : ℕ) {f : R₀}
    (hf : f ∈ (idealOfVars U K)^k) : σ f ∈ (idealOfVars U F)^k := by
  simp only [mem_pow_idealOfVars_iff'] at hf ⊢
  intro a ha
  rw [coeff_map, hf a ha, map_zero]

private def jetCoefficientMap (k : ℕ) : JetAlgebra K U k →+* JetAlgebra F U k :=
  Ideal.quotientMap _ σ (fun _ hf => map_mem_jetPower k hf)

private theorem jetCoefficientMap_mk (k : ℕ) (f : R₀) :
    jetCoefficientMap (F := F) k (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (σ f) := rfl

private def jetCoefficientLinear (k : ℕ) : JetAlgebra K U k →ₛₗ[σ] JetAlgebra F U k where
  toFun := jetCoefficientMap k
  map_add' := (jetCoefficientMap k).map_add
  map_smul' f z := by
    change jetCoefficientMap k (Ideal.Quotient.mk _ f * z) =
      Ideal.Quotient.mk _ (σ f) * jetCoefficientMap k z
    rw [map_mul, jetCoefficientMap_mk]

variable (block : J → B) (exp : J → U →₀ ℕ) {d : ℕ} (hd : ∀ j, (exp j).degree = d)

/-- The coefficient map preserves the shifted-monomial block relations. -/
def blockJetCoefficientMap (k : ℕ) : BlockJetQuotient (F := K) block exp hd k →ₛₗ[σ]
    BlockJetQuotient (F := F) block exp hd k := by
  let W₀ := LinearMap.range (blockJetMultiples (F := K) block exp hd k)
  let W₁ := LinearMap.range (blockJetMultiples (F := F) block exp hd k)
  let g : (J → JetAlgebra K U (k+d)) →ₛₗ[σ] (J → JetAlgebra F U (k+d)) :=
    { toFun := fun z j => jetCoefficientLinear (k+d) (z j)
      map_add' := fun x y => funext fun j => (jetCoefficientLinear (k+d)).map_add (x j) (y j)
      map_smul' := fun c x => funext fun j => (jetCoefficientLinear (k+d)).map_smulₛₗ c (x j) }
  apply W₀.liftQ (W₁.mkQ.comp g)
  rintro _ ⟨z, rfl⟩
  change W₁.mkQ (g (blockJetMultiples block exp hd k z)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨fun b => jetCoefficientMap k (z b), ?_⟩
  funext j
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (z (block j))
  change
    (show JetAlgebra F U k →ₗ[R₁] JetAlgebra F U (k+d) from
      hd j ▸ monomialJetShift (F := F) (exp j) k) (jetCoefficientMap k (z (block j))) =
    jetCoefficientMap (k+d)
      ((show JetAlgebra K U k →ₗ[R₀] JetAlgebra K U (k+d) from
        hd j ▸ monomialJetShift (F := K) (exp j) k) (z (block j)))
  rw [← hp, jetCoefficientMap_mk]
  generalize d = d' at hd ⊢
  cases hd j
  simp only [monomialJetShift_mk, jetCoefficientMap_mk, map_mul, map_monomial, map_one]

/-- Changing the coefficients commutes with the original free presentation. -/
theorem blockJetCoefficientMap_presentation (k : ℕ) (v : J → R₀) :
    blockJetCoefficientMap (F := F) block exp hd k (blockJetQuotientMap block exp hd k v) =
      blockJetQuotientMap block exp hd k (fun j => σ (v j)) := rfl

end HilbertQuarter.Box
