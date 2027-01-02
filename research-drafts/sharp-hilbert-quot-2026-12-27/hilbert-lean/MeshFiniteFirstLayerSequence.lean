import MeshFiniteChartFirstLayer
import MeshFiniteGrassmannianFamily
import JetEnumeration
import Mathlib.Tactic.Ring

/-! # First-layer chart conditions at every admissible length -/

noncomputable section
open scoped Classical
namespace HilbertQuarter.Mesh

open AlgebraicGeometry CategoryTheory
open Box ChartRing Monomial Module Lower QuotScheme MvPolynomial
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

/-- At every admissible length, the graph restriction of the reserved-ray
Grassmannian map agrees with the normalized chart closure of the prescribed
dimension and with its three first-layer conditions. -/
theorem finiteDepth_obstructed_chart_graphClosure (K : Type) [Field K]
    (m e d j n : ℕ) (hm : 0 < m) (he : 0 < e) (hd : 0 < d) (hdj : d < j)
    (hn : e*(jetExponents (Var m) (j+1) (j+1)).card ≤ n) :
    let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
    let b := e*layer m j-q*layer m (j-d)
    ∃ cap : ℕ,
      FirstLayerChartWithGraphClosure K (Fin e) m d n (b-1) ((b-1)/2)
        cap q ((b-1)^2/4) := by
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
  let M := ExtendedBlockRay (F := K) block ex hdegree p i i' hi hd hzero
    (k+1) (k+d) t (by omega)
  have hlength_add : finrank K M = n+a := by
    change finrank K (ExtendedBlockRay (F := K) block ex hdegree p i i' hi hd hzero
      (k+1) (k+d) t (by omega)) = n+a
    rw [hlen]
    exact Nat.add_sub_of_le hQle
  have hlength : finrank K M-a = n := by rw [hlength_add, Nat.add_sub_cancel]
  have hk : 1 ≤ k := by omega
  have hB : 0 < Fintype.card (FirstLayer (Var m) d) := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hcard : Fintype.card (Fin q) = Fintype.card (Fin e) ⌈/⌉ Fintype.card (FirstLayer (Var m) d) := by
    simp [q]
  have hparam : a*(finrank K H-a) = (b-1)^2/4 := by
    rw [hdimH]
    exact half_layer_parameters _
  let cap := max (k+1+d) (1+(k+d+t))
  have hgraph :=
    finiteBlock_generic_chart_with_graphClosure (K := K) (J := Fin e) (B := Fin q)
      (m := m) (d := d) block ex hdegree p i i' hi hd hzero k t a hk huni hB hcard ha
  change FirstLayerChartWithGraphClosure K (Fin e) m d (finrank K M-a)
    (finrank K H) a cap (Fintype.card (Fin q)) (a*(finrank K H-a)) at hgraph
  rw [hlength, Fintype.card_fin, hparam, hdimH] at hgraph
  exact ⟨cap, hgraph⟩

/-- At every admissible length, the reserved-ray construction gives a
scheme map from its Grassmannian and has the three first-layer conditions
throughout the prime evaluation closure of its graph chart. -/
theorem finiteDepth_obstructed_chart_and_grassmannian_family (K : Type) [Field K]
    (m e d j n : ℕ) (hm : 0 < m) (he : 0 < e) (hd : 0 < d) (hdj : d < j)
    (hn : e*(jetExponents (Var m) (j+1) (j+1)).card ≤ n) :
    let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
    let b := e*layer m j-q*layer m (j-d)
    FirstLayerChartWithClosure K (Fin e) m d n q ((b-1)^2/4) ∧
    ∃ cap : ℕ,
      let J₀ := (idealOfVars (Var m) K)^cap
      let D := presentedConditions (e := e) (n := n) J₀
      let a := (b-1)/2
      ∃ f : grassmannianScheme K (b-1) ((b-1)-a) ⟶ D.cutScheme,
        f ≫ D.cutBase = grassmannianBase K (b-1) ((b-1)-a) ∧ Mono f := by
  let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
  let b := e*layer m j-q*layer m (j-d)
  obtain ⟨cap, h⟩ := finiteDepth_obstructed_chart_graphClosure K m e d j n hm he hd hdj hn
  refine ⟨h.toFirstLayerChartWithClosure (half_layer_parameters (b-1)).symm, cap, ?_⟩
  unfold FirstLayerChartWithGraphClosure at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, G, hbase, hmono, _⟩ := h
  let I := (idealOfVars (Var m) K)^cap
  let r := (b-1)-((b-1)/2)
  let Family (generators rank : ℕ) :=
    let D := presentedConditions (e := generators) (n := n) I
    ∃ f : grassmannianScheme K (b-1) rank ⟶ D.cutScheme,
      f ≫ D.cutBase = grassmannianBase K (b-1) rank ∧ Mono f
  have hG : Family (Fintype.card (Fin e)) (Fintype.card (Fin r)) := ⟨G, hbase, hmono⟩
  exact (congrArg₂ Family (Fintype.card_fin e) (Fintype.card_fin r)).mp hG

/-- The normalized chart and all three first-layer properties at every
admissible length. -/
theorem finiteDepth_obstructed_chart_first_layer (K : Type) [Field K]
    (m e d j n : ℕ) (hm : 0 < m) (he : 0 < e) (hd : 0 < d) (hdj : d < j)
    (hn : e*(jetExponents (Var m) (j+1) (j+1)).card ≤ n) :
    let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
    let b := e*layer m j-q*layer m (j-d)
    FirstLayerChartWithClosure K (Fin e) m d n q ((b-1)^2/4) :=
  (finiteDepth_obstructed_chart_and_grassmannian_family K m e d j n hm he hd hdj hn).1

end HilbertQuarter.Mesh
