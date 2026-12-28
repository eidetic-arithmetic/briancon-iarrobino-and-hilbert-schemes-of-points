import MeshBlockPadding

/-! # Exact-length padded block examples -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open MvPolynomial Module

variable {F U : Type} [Field F] [Fintype U] [DecidableEq U]
local notation "R₀" => MvPolynomial U F
local notation "𝔪₀" => idealOfVars U F

variable {J B : Type} (block : J → B) (exponent : J → U →₀ ℕ) {d : ℕ}
  (hdegree : ∀ j, (exponent j).degree = d) (k : ℕ)
  (S : Submodule F (BlockJetQuotient (F := F) block exponent hdegree (k+1)))
  (hS : S ≤ (LinearMap.ker (blockJetReduction block exponent hdegree (Nat.le_succ k))).restrictScalars F)

/-- Adjoin the singleton padding position to a highest-layer block quotient. -/
abbrev PaddedBlockExample (i : U) (q : ℕ) :=
  BlockTopQuotient (F := F) block exponent hdegree k S hS × BlockPadding (F := F) i d q

private def topPresentation : (J → R₀) →ₗ[R₀] BlockTopQuotient block exponent hdegree k S hS :=
  (blockTopSubmodule block exponent hdegree k S hS).mkQ.comp
    (blockJetQuotientMap block exponent hdegree (k+1))

omit [Fintype U] [DecidableEq U] in
private theorem topPresentation_surjective :
    Function.Surjective (topPresentation block exponent hdegree k S hS) :=
  Submodule.mkQ_surjective _ |>.comp (blockJetQuotientMap_surjective block exponent hdegree (k+1))

/-- The padded example is a quotient of the original free polynomial
module with one additional generator. -/
def paddedBlockPresentation (i : U) (q : ℕ) :
    ((J ⊕ Unit) → R₀) →ₗ[R₀] PaddedBlockExample block exponent hdegree k S hS i q := by
  let left : ((J ⊕ Unit) → R₀) →ₗ[R₀] (J → R₀) :=
    { toFun v j := v (Sum.inl j)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let right : ((J ⊕ Unit) → R₀) →ₗ[R₀] BlockPadding (F := F) i d q :=
    (Ideal.Quotient.mkₐ R₀ (paddingIdeal (F := F) i d q)).toLinearMap.comp
    (LinearMap.proj (Sum.inr ()))
  exact ((topPresentation block exponent hdegree k S hS).comp left).prod right

private theorem paddedBlockPresentation_apply (i : U) (q : ℕ) (v : (J ⊕ Unit) → R₀) :
    paddedBlockPresentation block exponent hdegree k S hS i q v =
      (topPresentation block exponent hdegree k S hS (fun j => v (Sum.inl j)),
        Ideal.Quotient.mk _ (v (Sum.inr ()))) := rfl

theorem paddedBlockPresentation_surjective (i : U) (q : ℕ) :
    Function.Surjective (paddedBlockPresentation block exponent hdegree k S hS i q) := by
  rintro ⟨u,v⟩
  obtain ⟨a,ha⟩ := topPresentation_surjective block exponent hdegree k S hS u
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨Sum.elim a (fun _ => b),Prod.ext ha hb⟩

section Obstruction

variable [Fintype J] [DecidableEq J] [DecidableEq B]

omit [Fintype U] [DecidableEq U] in
private theorem relation_eval {T C : Type} [Fintype T] [DecidableEq T] [DecidableEq C]
    (part : T → C) (α : T → U →₀ ℕ) (b : C) (j : T) :
    jetBlockRelation (F := F) part α b j = if part j = b then monomial (α j) 1 else 0 := by
  simp [jetBlockRelation,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,eq_comm]

/-- The padded presentation satisfies the same disjoint block relations
with the padding generator its own singleton. -/
theorem paddedBlock_relations (i j : U) (hji : j ≠ i) (hd : 0 < d) (q : ℕ)
    (hunique : ∀ a b, block a = block b → exponent a = exponent b → a = b) :
    let part : J ⊕ Unit → B ⊕ Unit := Sum.map block id
    let α : J ⊕ Unit → U →₀ ℕ := Sum.elim exponent (fun _ => Finsupp.single j d)
    (∀ a, (α a).degree = d) ∧ (∀ a b, part a = part b → α a = α b → a = b) ∧
      ∀ b, paddedBlockPresentation block exponent hdegree k S hS i q (jetBlockRelation part α b) = 0 := by
  let part : J ⊕ Unit → B ⊕ Unit := Sum.map block id
  let α : J ⊕ Unit → U →₀ ℕ := Sum.elim exponent (fun _ => Finsupp.single j d)
  have hdeg : ∀ a, (α a).degree = d := by
    rintro (a|a)
    · exact hdegree a
    · exact Finsupp.degree_single j d
  have hun : ∀ a b, part a = part b → α a = α b → a = b := by
    rintro (a|a) (b|b) h₁ h₂
    · exact congrArg Sum.inl (hunique a b (Sum.inl.inj h₁) h₂)
    · exact False.elim (Sum.inl_ne_inr h₁)
    · exact False.elim (Sum.inr_ne_inl h₁)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  refine ⟨hdeg,hun,?_⟩
  rintro (b|b)
  · rw [paddedBlockPresentation_apply]
    have hl : (fun a => jetBlockRelation (F := F) part α (Sum.inl b) (Sum.inl a)) =
        jetBlockRelation block exponent b := by
      funext a
      simp only [relation_eval,part,Sum.map_inl,Sum.inl.injEq,α,Sum.elim_inl]
    have hr : jetBlockRelation (F := F) part α (Sum.inl b) (Sum.inr ()) = 0 := by
      simp [relation_eval,part]
    rw [hl,hr,map_zero]
    apply Prod.ext
    · change (blockTopSubmodule block exponent hdegree k S hS).mkQ
        (blockJetQuotientMap block exponent hdegree (k+1) (jetBlockRelation block exponent b)) = 0
      simp [blockJetQuotientMap_relation]
    · rfl
  · rw [paddedBlockPresentation_apply]
    have hl : (fun a => jetBlockRelation (F := F) part α (Sum.inr b) (Sum.inl a)) = 0 := by
      funext a
      simp [relation_eval,part]
    have hr : jetBlockRelation (F := F) part α (Sum.inr b) (Sum.inr ()) =
        monomial (Finsupp.single j d) 1 := by
      simp [relation_eval,part,α,Subsingleton.elim () b]
    rw [hl,hr,map_zero]
    exact Prod.ext rfl (Ideal.Quotient.eq_zero_iff_mem.mpr (paddingOtherPower i j hji hd q))

/-- The complete padded example has no scalar free quotient at depth `d+1`. -/
theorem paddedBlock_no_surjection (i j : U) (hji : j ≠ i) (hd : 0 < d) (q : ℕ)
    (hunique : ∀ a b, block a = block b → exponent a = exponent b → a = b)
    (f : PaddedBlockExample block exponent hdegree k S hS i q →ₗ[R₀] JetAlgebra F U (d+1)) :
    ¬ Function.Surjective f := by
  obtain ⟨hdeg,hun,hrel⟩ := paddedBlock_relations (F := F) block exponent hdegree k S hS i j hji hd q hunique
  exact jet_block_no_surjection _ _ _
    (paddedBlockPresentation_surjective block exponent hdegree k S hS i q) hdeg hun hrel f

end Obstruction

private def zeroBlockFree : BlockJetQuotient (F := F) block exponent hdegree 0 →ₗ[R₀]
    (J → JetAlgebra F U (0+d)) :=
  (LinearMap.range (blockJetMultiples (F := F) block exponent hdegree 0)).liftQ LinearMap.id (by
    rintro _ ⟨z,rfl⟩
    have hz : z = 0 := by
      funext b
      obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (z b)
      rw [← hp]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_zero,Ideal.one_eq_top]
      trivial
    simp [hz])

omit [Fintype U] [DecidableEq U] in
private theorem zeroBlockFree_surjective : Function.Surjective
    (zeroBlockFree (F := F) block exponent hdegree) := by
  intro x
  exact ⟨(LinearMap.range (blockJetMultiples (F := F) block exponent hdegree 0)).mkQ x,rfl⟩

private def topToFree : BlockTopQuotient (F := F) block exponent hdegree k S hS →ₗ[R₀]
    (J → JetAlgebra F U (0+d)) :=
  let z := (zeroBlockFree block exponent hdegree).comp (blockJetReduction block exponent hdegree (Nat.zero_le k))
  let w := blockJetReduction block exponent hdegree (Nat.le_succ k)
  (blockTopSubmodule block exponent hdegree k S hS).liftQ (z.comp w) (by
    intro v hv
    have hm : w v = 0 := LinearMap.mem_ker.mp (hS (show v ∈ S from hv))
    change z (w v) = 0
    rw [hm,map_zero])

omit [Fintype U] [DecidableEq U] in
private theorem topToFree_surjective : Function.Surjective (topToFree block exponent hdegree k S hS) := by
  intro x
  obtain ⟨u,rfl⟩ := zeroBlockFree_surjective block exponent hdegree x
  obtain ⟨v,rfl⟩ := blockJetReduction_surjective block exponent hdegree (Nat.zero_le k) u
  obtain ⟨w,rfl⟩ := blockJetReduction_surjective block exponent hdegree (Nat.le_succ k) v
  exact ⟨(blockTopSubmodule block exponent hdegree k S hS).mkQ w,rfl⟩

/-- At the relation depth, the same padded block example still maps onto
the full free jet module. -/
theorem paddedBlock_free_at_depth (i : U) (q : ℕ) :
    ∃ f : PaddedBlockExample block exponent hdegree k S hS i q →ₗ[R₀]
      ((J → JetAlgebra F U d) × JetAlgebra F U d), Function.Surjective f := by
  let u := topToFree block exponent hdegree k S hS
  let v := (Ideal.Quotient.factorₐ R₀ (paddingIdeal_le (F := F) i d q)).toLinearMap
  have hs : Function.Surjective (u.prodMap v) := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := topToFree_surjective block exponent hdegree k S hS a
    obtain ⟨y,hy⟩ := Ideal.Quotient.factor_surjective (paddingIdeal_le (F := F) i d q) b
    exact ⟨(x,y),Prod.ext hx hy⟩
  have h : ∃ f : PaddedBlockExample block exponent hdegree k S hS i q →ₗ[R₀]
      ((J → JetAlgebra F U (0+d)) × JetAlgebra F U d), Function.Surjective f := ⟨u.prodMap v,hs⟩
  exact Eq.mp (congrArg (fun t : ℕ => ∃ f : PaddedBlockExample block exponent hdegree k S hS i q →ₗ[R₀]
    ((J → JetAlgebra F U t) × JetAlgebra F U d), Function.Surjective f) (Nat.zero_add d)) h

section Length

variable [Fintype J]

private theorem jetAlgebra_finite_local (t : ℕ) : Module.Finite F (JetAlgebra F U t) := by
  let q := jetAlgebraCoeffs (F := F) (U := U) (n := t) (d := t) le_rfl
  exact Module.Finite.of_surjective q.symm.toLinearMap q.symm.surjective

theorem paddedBlock_length (i : U) (q : ℕ) :
    finrank F (PaddedBlockExample block exponent hdegree k S hS i q) =
      finrank F (BlockTopQuotient block exponent hdegree k S hS) + (jetExponents U d d).card + q := by
  let W := LinearMap.range (blockJetMultiples (F := F) block exponent hdegree (k+1))
  let T := blockTopSubmodule block exponent hdegree k S hS
  let _ : Module.Finite F (JetAlgebra F U (k+1+d)) := jetAlgebra_finite_local _
  let _ : Module.Finite F (JetAlgebra F U (d+q)) := jetAlgebra_finite_local _
  let _ : Module.Finite F (BlockTopQuotient block exponent hdegree k S hS) :=
    Module.Finite.of_surjective ((T.mkQ.comp W.mkQ).restrictScalars F)
      (T.mkQ_surjective.comp W.mkQ_surjective)
  let f := Ideal.Quotient.factorₐ F (pow_le_paddingIdeal (F := F) i d q)
  let _ : Module.Finite F (BlockPadding (F := F) i d q) := Module.Finite.of_surjective f.toLinearMap
    (Ideal.Quotient.factor_surjective (pow_le_paddingIdeal (F := F) i d q))
  change finrank F (_ × _) = _
  rw [finrank_prod,blockPadding_length]
  exact (Nat.add_assoc _ _ _).symm

/-- Any target length large enough to hold the highest-layer block
quotient and the padding jet occurs exactly. -/
theorem paddedBlock_exact_length (i : U) (n : ℕ)
    (hn : finrank F (BlockTopQuotient block exponent hdegree k S hS) + (jetExponents U d d).card ≤ n) :
    ∃ q, finrank F (PaddedBlockExample block exponent hdegree k S hS i q) = n := by
  refine ⟨n-(finrank F (BlockTopQuotient block exponent hdegree k S hS)+(jetExponents U d d).card),?_⟩
  rw [paddedBlock_length,Nat.add_sub_of_le hn]

end Length
end HilbertQuarter.Box
