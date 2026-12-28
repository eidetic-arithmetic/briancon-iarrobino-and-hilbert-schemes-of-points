import MeshFiniteBlockFamily
import MeshFirstObstruction
import JetEnumeration
import Mathlib.Tactic.Ring

/-! # All lengths for the minimum-block first obstruction -/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.Mesh

open Box ChartRing Monomial Module Lower MvPolynomial
attribute [local instance] varType

private theorem half_layer_parameters (b : ℕ) :
    (b/2)*(b-b/2) = b^2/4 := by
  let a := b/2
  have hb : b = b % 2 + 2*a := (Nat.mod_add_div b 2).symm
  have hmod : b % 2 < 2 := Nat.mod_lt _ (by decide)
  change a*(b-a) = b^2/4
  have hd : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hd with h | h
  · rw [h, zero_add] at hb
    rw [hb, show 2*a-a = a by omega]
    rw [mul_pow]
    change a*a = (4 * a^2) / 4
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4), pow_two]
  · rw [h] at hb
    rw [hb, show 1+2*a-a = 1+a by omega]
    have hs : (1+2*a)^2 = 4*(a*(1+a))+1 := by ring
    rw [hs, Nat.mul_add_div (by decide : 0 < 4)]
    simp

/-- The all-length construction uses the minimum number of block relations
and gives the exact half-layer parameter space of quotient kernels. -/
theorem finiteDepth_obstructed_family (K : Type) [Field K]
    (m e d j n : ℕ) (hm : 0 < m) (he : 0 < e) (hd : 0 < d) (hdj : d < j)
    (hn : e*(jetExponents (Var m) (j+1) (j+1)).card ≤ n) :
    let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
    let b := e*layer m j-q*layer m (j-d)
    let D := (b-1)^2/4
    let R := MvPolynomial (Var m) K
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V), finrank K V = D ∧
      ∃ I : V → Submodule R (Fin e → R), Function.Injective I ∧ ∀ x,
        finrank K ((Fin e → R) ⧸ I x) = n ∧
        finrank K (firstRelationSpace d (I x)) = q ∧
        (∃ f : ((Fin e → R) ⧸ I x) →ₗ[R] (Fin e → JetAlgebra K (Var m) d), Function.Surjective f) ∧
        (∀ f : ((Fin e → R) ⧸ I x) →ₗ[R] JetAlgebra K (Var m) (d+1), ¬ Function.Surjective f) ∧
        ∃ cap : ℕ, ∀ f ∈ (idealOfVars (Var m) K)^cap, ∀ z : (Fin e → R) ⧸ I x, f • z = 0 := by
  let i := (Box.order m).symm ⟨0, by omega⟩
  let i' := (Box.order m).symm ⟨1, by omega⟩
  have hi : i' ≠ i := by
    intro h
    have h' := congrArg Fin.val ((Box.order m).symm.injective h)
    change 1 = 0 at h'
    omega
  let E := firstLayerMonomials (Var m) d
  let v₀ : {a : Var m →₀ ℕ // a.degree = d} :=
    ⟨Finsupp.single i' d, Finsupp.degree_single _ _⟩
  let a₀ := E.symm v₀
  obtain ⟨block, exp, hsurj, huniq, hfirst⟩ := minimumBlockPacking a₀ e he
  let ex (r : Fin e) : Var m →₀ ℕ := (E (exp r)).val
  have hdegree (r : Fin e) : (ex r).degree = d := (E (exp r)).property
  have huni (r s : Fin e) (hbl : block r = block s) (hex : ex r = ex s) : r = s :=
    huniq r s hbl (E.injective (Subtype.ext hex))
  let p : Fin e := ⟨0, he⟩
  have hzero : ex p = Finsupp.single i' d := by
    change (E (exp ⟨0,he⟩)).val = _
    rw [hfirst, E.apply_symm_apply]
  let k := j-d
  have hkj : k+d = j := Nat.sub_add_cancel hdj.le
  have hksj : k+1+d = j+1 := by omega
  let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
  let b := e*layer m j-q*layer m k
  let N (t : ℕ) := (jetExponents (Var m) t t).card
  let Q := BlockJetQuotient (F := K) block ex hdegree (k+1)
  let H := (RetainedBlockTop (F := K) block ex hdegree p i i' hi hd hzero k).restrictScalars K
  have hQ := blockJet_quotient_length (F := K) block ex hdegree (k+1) hsurj
  change finrank K Q+(Fintype.card (Fin q))*N (k+1) = (Fintype.card (Fin e))*N (k+1+d) at hQ
  rw [Fintype.card_fin, Fintype.card_fin, congrArg N hksj] at hQ
  have htop := blockTop_length (F := K) block ex hdegree k hsurj
  let Top := (LinearMap.ker (blockJetReduction (F := K) block ex hdegree (Nat.le_succ k))).restrictScalars K
  change finrank K Top+(Fintype.card (Fin e))*N (k+d)+(Fintype.card (Fin q))*N (k+1) =
      (Fintype.card (Fin e))*N (k+1+d)+(Fintype.card (Fin q))*N k at htop
  have hN (t : ℕ) : N (t+1) = N t + layer m t := jetExponents_card_difference m t
  rw [Fintype.card_fin, Fintype.card_fin, congrArg N hksj, congrArg N hkj, hN j, hN k, Nat.mul_add, Nat.mul_add] at htop
  have hTop' : finrank K Top + q*layer m k = e*layer m j := by
    have h := calc
      (finrank K Top + q*layer m k) + (e*N j + q*N k)
          = finrank K Top + e*N j + (q*N k + q*layer m k) := by ac_rfl
      _ = e*N j + e*layer m j + q*N k := htop
      _ = e*layer m j + (e*N j + q*N k) := by ac_rfl
    exact Nat.add_right_cancel h
  have hTop : finrank K Top = b := Nat.eq_sub_of_add_eq hTop'
  have hH := retainedBlockTop_length (F := K) block ex hdegree p i i' hi hd hzero k
  change finrank K H + 1 = finrank K Top at hH
  rw [hTop] at hH
  have hdimH : finrank K H = b-1 := Nat.eq_sub_of_add_eq hH
  let a := (b-1)/2
  have ha : a ≤ finrank K H := by rw [hdimH]; exact Nat.div_le_self _ _
  let t := n+a-finrank K Q
  have hQle : finrank K Q ≤ n+a := calc
    finrank K Q ≤ finrank K Q + q*N (k+1) := Nat.le_add_right _ _
    _ = e*N (j+1) := hQ
    _ ≤ n := hn
    _ ≤ n+a := Nat.le_add_right _ _
  have hlen := extendedBlockRay_length (F := K) block ex hdegree p i i' hi hd hzero
    (k+1) (k+d) t (by omega)
  have hlength_add : n+a = finrank K (ExtendedBlockRay (F := K) block ex hdegree p i i' hi hd hzero
      (k+1) (k+d) t (by omega)) := by
    rw [hlen]
    exact (Nat.add_sub_of_le hQle).symm
  have hparam : a*(finrank K H-a) = (b-1)^2/4 := by
    rw [hdimH]
    exact half_layer_parameters _
  have hB : 0 < Fintype.card (FirstLayer (Var m) d) := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hcard : Fintype.card (Fin q) = Fintype.card (Fin e) ⌈/⌉ Fintype.card (FirstLayer (Var m) d) := by
    simp [q]
  obtain ⟨V,hAdd,hScalar,hV,I,hI,hparts⟩ := retainedPlane_parameter_family block ex hdegree p i i' hi hd hzero
    k t (by omega) huni hB hcard ha hlength_add
  refine ⟨V,hAdd,hScalar, hV.trans hparam,I,hI,?_⟩
  intro x
  obtain ⟨hlen,hMin,hfree,hobstruct,hpunct⟩ := hparts x
  rw [Fintype.card_fin] at hMin
  exact ⟨hlen,hMin,hfree,hobstruct,max (k+1+d) (1+(k+d+t)),hpunct⟩

end HilbertQuarter.Mesh
