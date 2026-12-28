import JetBlockQuotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # The highest layer of a truncated block quotient -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open MvPolynomial Module

variable {F U : Type} [Field F]
local notation "R₀" => MvPolynomial U F
local notation "𝔪₀" => idealOfVars U F

private def reduceJet (I : Type) {s t : ℕ} (h : s ≤ t) :
    (I → JetAlgebra F U t) →ₗ[R₀] (I → JetAlgebra F U s) :=
  LinearMap.pi (fun i => (Ideal.Quotient.factorₐ R₀ (Ideal.pow_le_pow_right h)).toLinearMap.comp
    (LinearMap.proj i))

private theorem reduceJet_mk (I : Type) {s t : ℕ} (h : s ≤ t)
    (v : I → JetAlgebra F U t) (i : I) (p : R₀) (he : v i = Ideal.Quotient.mk _ p) :
    reduceJet I h v i = Ideal.Quotient.mk _ p := by
  change Ideal.Quotient.factorₐ R₀ (Ideal.pow_le_pow_right h) (v i) = _
  rw [he]
  rfl

private theorem reduceJet_surjective (I : Type) {s t : ℕ} (h : s ≤ t) :
    Function.Surjective (reduceJet (F := F) (U := U) I h) := by
  intro z
  choose p hp using fun i => Ideal.Quotient.mk_surjective (z i)
  refine ⟨fun i => Ideal.Quotient.mk _ (p i),funext fun i => ?_⟩
  exact (reduceJet_mk I h _ i _ rfl).trans (hp i)

variable {J B : Type} (block : J → B) (exponent : J → U →₀ ℕ)
  {d : ℕ} (hdegree : ∀ j, (exponent j).degree = d)

private theorem multiples_mk (k : ℕ) (z : B → JetAlgebra F U k) (j : J) (p : R₀)
    (he : z (block j) = Ideal.Quotient.mk _ p) :
    blockJetMultiples block exponent hdegree k z j = Ideal.Quotient.mk _ (monomial (exponent j) 1 * p) := by
  change (show JetAlgebra F U k →ₗ[R₀] JetAlgebra F U (k+d) from
      hdegree j ▸ monomialJetShift (F := F) (exponent j) k) (z (block j)) = _
  rw [he]
  generalize d = d' at hdegree ⊢
  cases hdegree j
  rfl

private theorem reduces_multiples {s t : ℕ} (h : s ≤ t) (z : B → JetAlgebra F U t) :
    reduceJet J (Nat.add_le_add_right h d) (blockJetMultiples block exponent hdegree t z) =
      blockJetMultiples block exponent hdegree s (reduceJet B h z) := by
  funext j
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (z (block j))
  rw [reduceJet_mk J _ _ j _ (multiples_mk block exponent hdegree t z j p hp.symm),
    multiples_mk block exponent hdegree s _ j p (reduceJet_mk B h z (block j) p hp.symm)]

/-- Reduction between any two depths of the same system of block relations. -/
def blockJetReduction {s t : ℕ} (h : s ≤ t) :
    BlockJetQuotient (F := F) block exponent hdegree t →ₗ[R₀]
      BlockJetQuotient (F := F) block exponent hdegree s :=
  (LinearMap.range (blockJetMultiples block exponent hdegree t)).mapQ
    (LinearMap.range (blockJetMultiples block exponent hdegree s)) (reduceJet J (Nat.add_le_add_right h d))
    (by rintro _ ⟨z,rfl⟩; exact ⟨reduceJet B h z,(reduces_multiples block exponent hdegree h z).symm⟩)

theorem blockJetReduction_surjective {s t : ℕ} (h : s ≤ t) :
    Function.Surjective (blockJetReduction (F := F) block exponent hdegree h) := by
  intro y
  obtain ⟨u,rfl⟩ := (LinearMap.range (blockJetMultiples block exponent hdegree s)).mkQ_surjective y
  obtain ⟨v,rfl⟩ := reduceJet_surjective J (Nat.add_le_add_right h d) u
  exact ⟨(LinearMap.range (blockJetMultiples block exponent hdegree t)).mkQ v,rfl⟩

/-- The highest layer of a block quotient is killed by the coordinate
ideal. It can be quotiented by any of its field-linear subspaces. -/
theorem blockTop_annihilated (k : ℕ) (v : BlockJetQuotient (F := F) block exponent hdegree (k+1))
    (hv : blockJetReduction block exponent hdegree (Nat.le_succ k) v = 0)
    (p : R₀) (hp : p ∈ 𝔪₀) : p • v = 0 := by
  let W := LinearMap.range (blockJetMultiples (F := F) block exponent hdegree (k+1))
  let H := LinearMap.range (blockJetMultiples (F := F) block exponent hdegree k)
  let red := reduceJet (F := F) (U := U) J (Nat.add_le_add_right (Nat.le_succ k) d)
  obtain ⟨z,rfl⟩ := W.mkQ_surjective v
  change H.mkQ (red z) = 0 at hv
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨u,hu⟩ := hv
  obtain ⟨w,hw⟩ := reduceJet_surjective (F := F) (U := U) B (Nat.le_succ k) u
  let y := z-blockJetMultiples (F := F) block exponent hdegree (k+1) w
  have hy : red y = 0 := by
    change red (_-_) = 0
    rw [map_sub]
    change red z - reduceJet J (Nat.add_le_add_right (Nat.le_succ k) d)
      (blockJetMultiples block exponent hdegree (k+1) w) = 0
    rw [reduces_multiples block exponent hdegree (Nat.le_succ k),hw,hu,sub_self]
  have hWy : W.mkQ y = W.mkQ z := by
    change W.mkQ (_-_) = _
    rw [map_sub]
    exact sub_eq_self.mpr ((Submodule.Quotient.mk_eq_zero W).mpr ⟨w,rfl⟩)
  rw [← hWy,← map_smul]
  have hkill : p • y = 0 := by
    funext j
    obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (y j)
    have hl : Ideal.Quotient.mk (𝔪₀^(k+d)) f = 0 := by
      rw [← reduceJet_mk J (Nat.add_le_add_right (Nat.le_succ k) d) y j f hf.symm]
      exact congrFun hy j
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hl
    change p • y j = 0
    rw [← hf]
    change Ideal.Quotient.mk _ (p*f) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [show k+1+d = k+d+1 by omega,pow_succ']
    exact Ideal.mul_mem_mul hp hmem
  rw [hkill,map_zero]

/-- A field-linear subspace in the highest layer gives a polynomial-linear
relation submodule with the same underlying subspace. -/
def blockTopSubmodule (k : ℕ)
    (S : Submodule F (BlockJetQuotient (F := F) block exponent hdegree (k+1)))
    (hS : S ≤ (LinearMap.ker (blockJetReduction block exponent hdegree (Nat.le_succ k))).restrictScalars F) :
    Submodule R₀ (BlockJetQuotient (F := F) block exponent hdegree (k+1)) where
  carrier := S
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem
  smul_mem' p v hv := by
    have hp : p-C (constantCoeff p) ∈ 𝔪₀ := by
      rw [← pow_one 𝔪₀,mem_pow_idealOfVars_iff']
      intro a ha
      have he := (Finsupp.degree_eq_zero_iff a).mp (Nat.lt_one_iff.mp ha)
      subst a
      simp [constantCoeff_eq]
    have hdiff := blockTop_annihilated block exponent hdegree k v
      (LinearMap.mem_ker.mp (hS hv)) (p-C (constantCoeff p)) hp
    rw [sub_smul,sub_eq_zero] at hdiff
    rw [hdiff, ← MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_smul R₀]
    exact S.smul_mem _ hv

/-- The quotient by a chosen subspace of the highest layer. -/
abbrev BlockTopQuotient (k : ℕ)
    (S : Submodule F (BlockJetQuotient (F := F) block exponent hdegree (k+1)))
    (hS : S ≤ (LinearMap.ker (blockJetReduction block exponent hdegree (Nat.le_succ k))).restrictScalars F) :=
  BlockJetQuotient (F := F) block exponent hdegree (k+1) ⧸ blockTopSubmodule block exponent hdegree k S hS

section Obstruction

variable [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J] [DecidableEq B]

/-- All highest-layer quotients retain the obstruction to a free scalar
quotient at degree `d+1`. -/
theorem blockTopQuotient_no_surjection (k : ℕ)
    (S : Submodule F (BlockJetQuotient (F := F) block exponent hdegree (k+1)))
    (hS : S ≤ (LinearMap.ker (blockJetReduction block exponent hdegree (Nat.le_succ k))).restrictScalars F)
    (hunique : ∀ j j', block j = block j' → exponent j = exponent j' → j = j')
    (f : BlockTopQuotient block exponent hdegree k S hS →ₗ[R₀] JetAlgebra F U (d+1)) :
    ¬ Function.Surjective f := by
  intro hf
  let W := blockTopSubmodule block exponent hdegree k S hS
  exact blockJetQuotient_no_surjection block exponent hdegree (k+1) hunique
    (f.comp W.mkQ) (hf.comp W.mkQ_surjective)

end Obstruction

section Length

variable [Fintype U] [DecidableEq U] [Fintype J]

/-- The truncated block quotient is finite-dimensional over the ground field. -/
theorem blockJet_finite (t : ℕ) : Module.Finite F (BlockJetQuotient (F := F) block exponent hdegree t) := by
  let q := jetAlgebraCoeffs (F := F) (U := U) (n := t+d) (d := t+d) le_rfl
  let _ : Module.Finite F (JetAlgebra F U (t+d)) :=
    Module.Finite.of_surjective q.symm.toLinearMap q.symm.surjective
  let W := LinearMap.range (blockJetMultiples (F := F) block exponent hdegree t)
  exact Module.Finite.of_surjective (W.mkQ.restrictScalars F) W.mkQ_surjective

/-- Exact top-layer length as the difference of consecutive block quotients. -/
theorem blockTop_length [Fintype B] (k : ℕ) (hs : Function.Surjective block) :
    let f := blockJetReduction (F := F) block exponent hdegree (Nat.le_succ k)
    finrank F ((LinearMap.ker f).restrictScalars F) +
      Fintype.card J * (jetExponents U (k+d) (k+d)).card +
      Fintype.card B * (jetExponents U (k+1) (k+1)).card =
        Fintype.card J * (jetExponents U (k+1+d) (k+1+d)).card +
        Fintype.card B * (jetExponents U k k).card := by
  let f := blockJetReduction (F := F) block exponent hdegree (Nat.le_succ k)
  let _ := blockJet_finite (F := F) block exponent hdegree (k+1)
  have hsurj : Function.Surjective (f.restrictScalars F) :=
    blockJetReduction_surjective block exponent hdegree (Nat.le_succ k)
  have hfin := (f.restrictScalars F).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top] at hfin
  change finrank F (BlockJetQuotient (F := F) block exponent hdegree k) +
    finrank F ((LinearMap.ker f).restrictScalars F) =
      finrank F (BlockJetQuotient (F := F) block exponent hdegree (k+1)) at hfin
  have hhi := blockJet_quotient_length (F := F) block exponent hdegree (k+1) hs
  have hlo := blockJet_quotient_length (F := F) block exponent hdegree k hs
  change finrank F ((LinearMap.ker f).restrictScalars F) + _ + _ = _
  rw [← hlo]
  calc
    _ = (finrank F (BlockJetQuotient (F := F) block exponent hdegree k) +
        finrank F ((LinearMap.ker f).restrictScalars F) +
          Fintype.card B * (jetExponents U (k+1) (k+1)).card) +
            Fintype.card B * (jetExponents U k k).card := by ac_rfl
    _ = _ := by rw [hfin,hhi]

/-- A chosen highest-layer quotient removes precisely the field dimension
of the selected relation subspace. -/
theorem blockTopQuotient_length (k : ℕ)
    (S : Submodule F (BlockJetQuotient (F := F) block exponent hdegree (k+1)))
    (hS : S ≤ (LinearMap.ker (blockJetReduction block exponent hdegree (Nat.le_succ k))).restrictScalars F) :
    finrank F (BlockTopQuotient block exponent hdegree k S hS) + finrank F S =
      finrank F (BlockJetQuotient (F := F) block exponent hdegree (k+1)) := by
  let _ := blockJet_finite (F := F) block exponent hdegree (k+1)
  let W := blockTopSubmodule block exponent hdegree k S hS
  have hl := S.finrank_quotient_add_finrank
  change finrank F (_ ⧸ W.restrictScalars F) + finrank F S = _ at hl
  rw [(Submodule.Quotient.restrictScalarsEquiv F W).finrank_eq] at hl
  exact hl

/-- Every rank up to the dimension of the highest layer occurs as the
rank of the relation subspace. -/
theorem blockTop_subspace_rank (k : ℕ) (a : ℕ) :
    let K := (LinearMap.ker (blockJetReduction (F := F) block exponent hdegree (Nat.le_succ k))).restrictScalars F
    a ≤ finrank F K → ∃ S : Submodule F (BlockJetQuotient block exponent hdegree (k+1)),
      S ≤ K ∧ finrank F S = a := by
  let _ := blockJet_finite (F := F) block exponent hdegree (k+1)
  let K := (LinearMap.ker (blockJetReduction (F := F) block exponent hdegree (Nat.le_succ k))).restrictScalars F
  change a ≤ finrank F K → _
  intro ha
  let b := finBasis F K
  let W := Submodule.span F (Set.range (fun j : Fin a => b (Fin.castLE ha j)))
  refine ⟨W.map K.subtype,?_ ,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · rw [Submodule.finrank_map_subtype_eq]
    have hi := b.linearIndependent.comp (Fin.castLE ha) (Fin.castLE_injective ha)
    exact (finrank_span_eq_card hi).trans (Fintype.card_fin a)

omit [Fintype U] [DecidableEq U] [Fintype J] in
/-- Graphs of linear maps give an injective affine parameter space of
subspaces of a fixed dimension in the containing space. -/
theorem subspace_graph_parameters {Q : Type} [AddCommGroup Q] [Module F Q] [Module.Finite F Q]
    {S K : Submodule F Q} (hS : S ≤ K) {a : ℕ} (hSa : finrank F S = a) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V),
      finrank F V = a*(finrank F K-a) ∧
      ∃ G : V → Submodule F Q, Function.Injective G ∧ ∀ v, G v ≤ K ∧ finrank F (G v) = a := by
  let W := S.comap K.subtype
  have hWa : finrank F W = a := ((Submodule.submoduleOfEquivOfLe hS).finrank_eq).trans hSa
  obtain ⟨T,hT⟩ := W.exists_isCompl
  let E := W.prodEquivOfIsCompl T hT
  have hTdim : finrank F T = finrank F K-a := by
    have h := E.finrank_eq
    rw [finrank_prod,hWa] at h
    omega
  let i := K.subtype.comp E.toLinearMap
  have hi : Function.Injective i := K.injective_subtype.comp E.injective
  refine ⟨W →ₗ[F] T,inferInstance,inferInstance,?_ ,fun v => v.graph.map i,?_ ,?_⟩
  · rw [finrank_linearMap,hWa,hTdim]
  · intro v w h
    have he := Submodule.map_injective_of_injective hi h
    apply LinearMap.ext
    intro x
    exact (LinearMap.mem_graph_iff w (x,v x)).mp (he ▸ (show (x,v x) ∈ v.graph from rfl))
  · intro v
    refine ⟨?_,?_⟩
    · rintro _ ⟨z,_,rfl⟩
      exact (E z).property
    · rw [← (Submodule.equivMapOfInjective i hi v.graph).finrank_eq,LinearMap.graph_eq_range_prod]
      exact (LinearMap.finrank_range_of_inj (f := LinearMap.id.prod v)
        (fun _ _ h => congrArg Prod.fst h)).trans hWa

/-- The usual graph coordinates give an injective affine parameter space
for the fixed-rank highest-layer relation subspaces. -/
theorem blockTop_graph_parameters (k a : ℕ) :
    let Q := BlockJetQuotient (F := F) block exponent hdegree (k+1)
    let K := (LinearMap.ker (blockJetReduction (F := F) block exponent hdegree (Nat.le_succ k))).restrictScalars F
    a ≤ finrank F K → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V),
      finrank F V = a*(finrank F K-a) ∧
      ∃ G : V → Submodule F Q, Function.Injective G ∧ ∀ v, G v ≤ K ∧ finrank F (G v) = a := by
  let _ := blockJet_finite (F := F) block exponent hdegree (k+1)
  let K := (LinearMap.ker (blockJetReduction (F := F) block exponent hdegree (Nat.le_succ k))).restrictScalars F
  change a ≤ finrank F K → _
  intro ha
  obtain ⟨S,hS,hSa⟩ := blockTop_subspace_rank (F := F) block exponent hdegree k a ha
  exact subspace_graph_parameters hS hSa

end Length
end HilbertQuarter.Box
