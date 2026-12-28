import MeshBlockLayers

/-! # A padding summand with all lower jets and one surviving pure string -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Box
open MvPolynomial Module Finset

variable {F U : Type} [Field F] [Fintype U] [DecidableEq U]
local notation "R₀" => MvPolynomial U F
local notation "𝔪₀" => idealOfVars U F

private def lowExponent (a : U →₀ ℕ) {d : ℕ} (ha : a.degree < d) : jetExponents U d d := by
  refine ⟨fun j => ⟨a j,(Finsupp.le_degree j a).trans_lt ha⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [← Finsupp.degree_eq_sum] using ha

private theorem lowExponent_vector (a : U →₀ ℕ) {d : ℕ} (ha : a.degree < d) :
    jetExponentVector (lowExponent a ha).val = a := by
  ext j
  rw [jetExponentVector_apply]
  rfl

private theorem bounded_degree {d : ℕ} (a : jetExponents U d d) :
    (jetExponentVector a.val).degree < d := by
  rw [Finsupp.degree_eq_sum]
  simpa only [jetExponentVector_apply] using (mem_filter.mp a.property).2

private def paddingExponent (i : U) (d q : ℕ) : jetExponents U d d ⊕ Fin q → U →₀ ℕ
  | .inl a => jetExponentVector a.val
  | .inr j => Finsupp.single i (d+j.val)

private theorem paddingExponent_injective (i : U) (d q : ℕ) :
    Function.Injective (paddingExponent i d q) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Subtype.ext (jetExponentVector_injective h))
  · have he := congrArg Finsupp.degree h
    change (jetExponentVector a.val).degree = (Finsupp.single i (d+b.val)).degree at he
    rw [Finsupp.degree_single] at he
    have hl := bounded_degree a
    omega
  · have he := congrArg Finsupp.degree h
    change (Finsupp.single i (d+a.val)).degree = (jetExponentVector b.val).degree at he
    rw [Finsupp.degree_single] at he
    have hl := bounded_degree b
    omega
  · have he := congrArg Finsupp.degree h
    change (Finsupp.single i (d+a.val)).degree = (Finsupp.single i (d+b.val)).degree at he
    rw [Finsupp.degree_single,Finsupp.degree_single] at he
    exact congrArg Sum.inr (Fin.ext (by omega))

private theorem paddingStandard_down (i : U) (d q : ℕ) :
    IsLowerSet (Set.range (paddingExponent i d q)) := by
  intro b a hab hb
  by_cases hlo : a.degree < d
  · exact ⟨Sum.inl (lowExponent a hlo),lowExponent_vector a hlo⟩
  obtain ⟨x,rfl⟩ := hb
  cases x with
  | inl x => exact False.elim (hlo ((Finsupp.degree_mono hab).trans_lt (bounded_degree x)))
  | inr x =>
    change a ≤ Finsupp.single i (d+x.val) at hab
    have ha : a = Finsupp.single i (a i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp
      · rw [Finsupp.single_eq_of_ne h]
        apply Nat.eq_zero_of_le_zero
        exact (hab j).trans (by simp [Finsupp.single_eq_of_ne h])
    have hdeg : a.degree = a i := by nth_rw 1 [ha]; rw [Finsupp.degree_single]
    have hbounds : d ≤ a i ∧ a i < d+q := by
      have hh := hab i
      simp only [Finsupp.single_eq_same] at hh
      have := x.isLt
      omega
    refine ⟨Sum.inr ⟨a i-d, by omega⟩,?_⟩
    change Finsupp.single i (d+(a i-d)) = a
    rw [Nat.add_sub_of_le hbounds.1]
    exact ha.symm

/-- Kill exactly the monomials outside the depth-`d` jet and the `q`
additional pure powers of the selected variable. -/
def paddingIdeal (i : U) (d q : ℕ) : Ideal R₀ :=
  restrictSupportIdeal _ _ (paddingStandard_down i d q).compl

abbrev BlockPadding (i : U) (d q : ℕ) := R₀ ⧸ paddingIdeal (F := F) i d q

private def padCoeff (i : U) (d q : ℕ) : R₀ →ₗ[F] ((jetExponents U d d ⊕ Fin q) → F) where
  toFun p a := p.coeff (paddingExponent i d q a)
  map_add' p p' := by funext a; simp
  map_smul' c p := by funext a; simp

private theorem padCoeff_ker (i : U) (d q : ℕ) :
    (padCoeff (F := F) i d q).ker = (paddingIdeal (F := F) i d q).restrictScalars F := by
  ext p
  change padCoeff i d q p = 0 ↔ (↑p.support : Set (U →₀ ℕ)) ⊆ (Set.range (paddingExponent i d q))ᶜ
  simp only [Set.subset_def,Finset.mem_coe,MvPolynomial.mem_support_iff,Set.mem_compl_iff,Set.mem_range]
  constructor
  · intro h a ha ⟨x,hx⟩
    exact ha (hx ▸ congrFun h x)
  · intro h
    funext x
    exact not_not.mp (fun hx => h _ hx ⟨x,rfl⟩)

private theorem padCoeff_surjective (i : U) (d q : ℕ) :
    Function.Surjective (padCoeff (F := F) i d q) := by
  intro v
  refine ⟨∑ a, monomial (paddingExponent i d q a) (v a),?_⟩
  funext a
  change (∑ b, monomial (paddingExponent i d q b) (v b)).coeff (paddingExponent i d q a) = v a
  rw [coeff_sum,sum_eq_single a]
  · simp
  · intro b _ hb
    simp [coeff_monomial,(paddingExponent_injective i d q).ne hb]
  · simp

/-- The padding summand adds exactly `q` to the length of the depth-`d` jet. -/
theorem blockPadding_length (i : U) (d q : ℕ) :
    finrank F (BlockPadding (F := F) i d q) = (jetExponents U d d).card + q := by
  let f := padCoeff (F := F) i d q
  let E : BlockPadding (F := F) i d q ≃ₗ[F] ((jetExponents U d d ⊕ Fin q) → F) :=
    (Submodule.Quotient.restrictScalarsEquiv F (paddingIdeal i d q)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (padCoeff_ker i d q).symm).trans
        (f.quotKerEquivOfSurjective (padCoeff_surjective i d q)))
  rw [E.finrank_eq,finrank_pi,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]

/-- All relations of the padding summand have degree at least `d`. -/
theorem paddingIdeal_le (i : U) (d q : ℕ) : paddingIdeal (F := F) i d q ≤ 𝔪₀^d := by
  intro p hp
  rw [mem_pow_idealOfVars_iff']
  intro a ha
  have hh : padCoeff i d q p = 0 := by
    change p ∈ (paddingIdeal (F := F) i d q).restrictScalars F at hp
    rwa [← padCoeff_ker] at hp
  have he := congrFun hh (Sum.inl (lowExponent a ha))
  change p.coeff (jetExponentVector (lowExponent a ha).val) = 0 at he
  rwa [lowExponent_vector] at he

/-- The padding summand is punctual and the extra powers stop at depth `d+q`. -/
theorem pow_le_paddingIdeal (i : U) (d q : ℕ) : 𝔪₀^(d+q) ≤ paddingIdeal (F := F) i d q := by
  intro p hp
  rw [mem_pow_idealOfVars_iff'] at hp
  change p ∈ (paddingIdeal (F := F) i d q).restrictScalars F
  rw [← padCoeff_ker]
  funext a
  apply hp
  cases a with
  | inl a => exact (bounded_degree a).trans_le (Nat.le_add_right d q)
  | inr a =>
    change (Finsupp.single i (d+a.val)).degree < _
    rw [Finsupp.degree_single]
    exact Nat.add_lt_add_left a.isLt d

/-- The singleton padding position supplies its own other-variable
monomial relation of degree `d`. -/
theorem paddingOtherPower (i j : U) (hij : j ≠ i) {d : ℕ} (hd : 0 < d) (q : ℕ) :
    monomial (Finsupp.single j d) (1:F) ∈ paddingIdeal i d q := by
  change _ ∈ (paddingIdeal (F := F) i d q).restrictScalars F
  rw [← padCoeff_ker]
  funext a
  have hn : Finsupp.single j d ≠ paddingExponent i d q a := by
    cases a with
    | inl a =>
      intro he
      have hh := bounded_degree a
      change Finsupp.single j d = jetExponentVector a.val at he
      rw [← he,Finsupp.degree_single] at hh
      omega
    | inr a =>
      intro he
      have hh := congrFun (congrArg DFunLike.coe he) j
      change Finsupp.single j d j = Finsupp.single i (d+a.val) j at hh
      simp [Finsupp.single_eq_of_ne hij] at hh
      omega
  exact (coeff_monomial _ _ _).trans (ite_eq_right hn)

/-- The pure ray is finite-dimensional, including at its initial length. -/
theorem paddingRay_finite (i : U) (q : ℕ) :
    Module.Finite F (BlockPadding (F := F) i 1 q) := by
  apply Module.finite_of_finrank_pos
  rw [blockPadding_length]
  have hpos : 0 < (jetExponents U 1 1).card := Finset.card_pos.mpr
    ⟨fun _ => 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  omega

/-- A padding summand of initial depth one retains exactly the powers
of its selected variable through the stated last degree. -/
theorem paddingRay_mem_iff (i : U) (j : ℕ) (f : R₀) :
    f ∈ paddingIdeal i 1 j ↔ ∀ t ≤ j, f.coeff (Finsupp.single i t) = 0 := by
  change f ∈ (paddingIdeal (F := F) i 1 j).restrictScalars F ↔ _
  rw [← padCoeff_ker, LinearMap.mem_ker]
  constructor
  · intro h t ht
    cases t with
    | zero =>
      have hz := congrFun h (Sum.inl (lowExponent 0 (by simp : (0 : U →₀ ℕ).degree < 1)))
      change f.coeff (jetExponentVector (lowExponent 0 _).val) = 0 at hz
      simpa only [lowExponent_vector, Finsupp.single_zero] using hz
    | succ t =>
      have ht' : t < j := by omega
      have hz := congrFun h (Sum.inr ⟨t, ht'⟩)
      change f.coeff (Finsupp.single i (1+t)) = 0 at hz
      simpa only [Nat.add_comm] using hz
  · intro h
    funext a
    cases a with
    | inl a =>
      change f.coeff (jetExponentVector a.val) = 0
      have hd : (jetExponentVector a.val).degree < 1 := bounded_degree a
      have hzero := (Finsupp.degree_eq_zero_iff _).mp (Nat.lt_one_iff.mp hd)
      simpa only [hzero, Finsupp.single_zero] using h 0 (Nat.zero_le _)
    | inr a =>
      exact h (1+a.val) (by have := a.isLt; omega)

/-- A positive power in any other variable vanishes on the pure ray. -/
theorem paddingRay_otherPower (i i' : U) (hii' : i' ≠ i) {d : ℕ}
    (hd : 0 < d) (q : ℕ) :
    monomial (Finsupp.single i' d) (1:F) ∈ paddingIdeal i 1 q := by
  rw [paddingRay_mem_iff]
  intro t _
  have hne : (Finsupp.single i' d : U →₀ ℕ) ≠ Finsupp.single i t := by
    intro h
    have hs := congrArg (fun a : U →₀ ℕ => a i') h
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hii'] at hs
    omega
  simp [coeff_monomial, hne]

/-- The quotient map between two lengths of the same pure ray. -/
def paddingRayReduction (i : U) {j k : ℕ} (h : j ≤ k) :
    BlockPadding (F := F) i 1 k →ₗ[R₀] BlockPadding (F := F) i 1 j :=
  (Ideal.Quotient.factorₐ R₀ (show paddingIdeal (F := F) i 1 k ≤ paddingIdeal i 1 j from by
    intro f hf
    exact (paddingRay_mem_iff i j f).mpr
      (fun t ht => (paddingRay_mem_iff i k f).mp hf t (ht.trans h)))).toLinearMap

theorem paddingRayReduction_surjective (i : U) {j k : ℕ} (h : j ≤ k) :
    Function.Surjective (paddingRayReduction (F := F) i h) := by
  intro v
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
  exact ⟨Ideal.Quotient.mk _ f, rfl⟩

/-- A ray vector vanishing through degree `j` has a representative
supported in total degrees strictly above `j`. -/
theorem paddingRay_high_representative (i : U) {j k : ℕ} (h : j ≤ k)
    (z : BlockPadding (F := F) i 1 k) (hz : paddingRayReduction i h z = 0) :
    ∃ f ∈ 𝔪₀^(j+1), Ideal.Quotient.mk (paddingIdeal i 1 k) f = z := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hg : g ∈ paddingIdeal i 1 j := Ideal.Quotient.eq_zero_iff_mem.mp hz
  let f : R₀ := ∑ t : Fin (k+1), monomial (Finsupp.single i t.val)
    (g.coeff (Finsupp.single i t.val))
  have he (t : Fin (k+1)) : f.coeff (Finsupp.single i t.val) =
      g.coeff (Finsupp.single i t.val) := by
    simp only [f, coeff_sum, coeff_monomial]
    rw [sum_eq_single t]
    · simp
    · intro u _ hne
      have hk : Finsupp.single i u.val ≠ Finsupp.single i t.val := by
        intro hk
        have := congrArg Finsupp.degree hk
        simp only [Finsupp.degree_single] at this
        exact hne (Fin.ext this)
      simp [hk]
    · simp
  refine ⟨f, ?_, Ideal.Quotient.eq.mpr ?_⟩
  · rw [mem_pow_idealOfVars_iff']
    intro a ha
    by_cases hh : ∃ t : Fin (k+1), a = Finsupp.single i t.val
    · obtain ⟨t, rfl⟩ := hh
      rw [Finsupp.degree_single] at ha
      exact (he t).trans ((paddingRay_mem_iff i j g).mp hg t (by omega))
    · simp only [f, coeff_sum]
      apply Finset.sum_eq_zero
      intro t _
      exact (coeff_monomial _ _ _).trans (ite_eq_right (fun ht => hh ⟨t, ht.symm⟩))
  · rw [paddingRay_mem_iff]
    intro t ht
    rw [coeff_sub, he ⟨t, by omega⟩, sub_self]

end HilbertQuarter.Box
