import MeshStrictScalar
import MeshChartRigidity

/-! # Volume-matched jet depths and packet bounds -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Mesh
open Box Finset Lower Monomial ChartRing
attribute [local instance] varType

def baseRadius (m : ℕ) (H : ℝ) : ℝ :=
  ((fac (m+1) : ℝ)*H)^((m+1:ℝ)⁻¹)

theorem meshRadius_zero (m h : ℕ) : meshRadius m h 0 = baseRadius m h := by
  simp [meshRadius, baseRadius, chargeRatio]

theorem baseRadius_nonneg (m : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ baseRadius m H := by unfold baseRadius; positivity

theorem baseRadius_mono (m : ℕ) {H H' : ℝ} (hH : 0 ≤ H) (hHH' : H ≤ H') :
    baseRadius m H ≤ baseRadius m H' := by
  unfold baseRadius
  exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hH)
    (mul_le_mul_of_nonneg_left hHH' (Nat.cast_nonneg _)) (by positivity)

theorem baseRadius_pow (m : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    baseRadius m H ^ (m+1) = (fac (m+1):ℝ)*H := by
  unfold baseRadius
  rw [← show (((m+1 : ℕ):ℝ)) = (m:ℝ)+1 by simp]
  exact Real.rpow_inv_natCast_pow (mul_nonneg (Nat.cast_nonneg (fac (m+1))) hH) (Nat.succ_ne_zero m)

theorem baseRadius_ge {m : ℕ} {H R : ℝ} (hH : 0 ≤ H) (h : R^(m+1) ≤ H) :
    R ≤ baseRadius m H := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (baseRadius_nonneg _ hH)
  rw [baseRadius_pow m hH]
  exact h.trans (le_mul_of_one_le_left hH (by exact_mod_cast fac_pos (m+1)))

theorem baseRadius_le {m : ℕ} (hm : 0 < m) {H : ℝ} (hH : (fac (m+1):ℝ) ≤ H) :
    baseRadius m H ≤ H := by
  have hH' : (1 : ℝ) ≤ H := (by exact_mod_cast fac_pos (m+1) : (1 : ℝ) ≤ fac (m+1)).trans hH
  have hnon : 0 ≤ H := zero_le_one.trans hH'
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) hnon
  rw [baseRadius_pow m hnon]
  exact (mul_le_mul_of_nonneg_right hH hnon).trans
    (by simpa only [pow_two] using pow_le_pow_right₀ hH' (show 2 ≤ m+1 by omega))

/-- Any term missing at the deeper probe depth is a strict scalar omission
in a position whose size is close to the mean. -/
theorem missingLow_of_failed {m e n : ℕ} (O : Finset (Idx (Var m) e n))
    {j : Fin e} {ε H : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) (hH : 0 ≤ H)
    (hsize : (1-ε/8)*H ≤ (size O j : ℝ))
    (hfail : j ∈ failedPositions O ⌊(1-ε/2)*baseRadius m H⌋₊) :
    MissingLow O j (ε/8) := by
  obtain ⟨a,ha,ham⟩ := (mem_filter.mp hfail).2
  have hd : (degree (j,a) : ℝ) ≤ (1-ε/2)*baseRadius m H := by
    have hlt : degree (j,a) < ⌊(1-ε/2)*baseRadius m H⌋₊ := (mem_filter.mp ha).2
    exact (show (degree (j,a) : ℝ) ≤ (⌊(1-ε/2)*baseRadius m H⌋₊ : ℕ) by
      exact_mod_cast hlt.le).trans (Nat.floor_le (mul_nonneg (by linarith) (baseRadius_nonneg _ hH)))
  have hεp : 0 < 1-ε/8 := by linarith
  have hεu : 1-ε/8 ≤ 1 := by linarith
  have hr : 1-ε/8 ≤ (1-ε/8)^((m+1:ℝ)⁻¹) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hεp hεu
      (show (m+1:ℝ)⁻¹ ≤ 1 by
        rw [inv_le_one₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m])
  have hscale : (1-ε/8)*baseRadius m H ≤ baseRadius m (size O j) := by
    calc
      _ ≤ (1-ε/8)^((m+1:ℝ)⁻¹)*baseRadius m H :=
        mul_le_mul_of_nonneg_right hr (baseRadius_nonneg _ hH)
      _ = baseRadius m ((1-ε/8)*H) := by
        unfold baseRadius
        rw [← Real.mul_rpow hεp.le (mul_nonneg (Nat.cast_nonneg _) hH)]
        congr 1
        ring
      _ ≤ _ := baseRadius_mono _ (mul_nonneg hεp.le hH) hsize
  refine ⟨(j,a),rfl,ham,?_⟩
  rw [meshRadius_zero]
  have h' := mul_le_mul_of_nonneg_left hscale hεp.le
  have he : 1-ε/2 ≤ (1-ε/8)*(1-ε/8) := by nlinarith only [sq_nonneg ε, hε]
  exact hd.trans ((mul_le_mul_of_nonneg_right he (baseRadius_nonneg _ hH)).trans (by nlinarith only [h']))

section Packet
variable {U : Type} [Fintype U] [DecidableEq U] {n s t Q : ℕ}

theorem jetExponents_upper (t : ℕ) :
    (jetExponents U n t).card ≤ t ^ Fintype.card U := by
  let f (x : jetExponents U n t) (i : U) : Fin t :=
    ⟨(x.val i).val,(single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
      (mem_filter.mp x.property).2⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => Fin.ext (congrArg (fun a : Fin t => a.val) (congrFun h i)))
  simpa using Fintype.card_le_of_injective f hf

theorem jetExponents_lower (hQ : Q ≤ n) (hvol : Fintype.card U * Q < s) :
    Q ^ Fintype.card U ≤ (jetExponents U n s).card := by
  let f (x : U → Fin Q) : jetExponents U n s :=
    ⟨fun i => ⟨(x i).val,(x i).isLt.trans_le hQ⟩,mem_filter.mpr ⟨mem_univ _,by
      refine lt_of_le_of_lt ?_ hvol
      calc
        _ ≤ ∑ _ : U, Q := sum_le_sum fun i _ => (x i).isLt.le
        _ = _ := by simp [Nat.mul_comm]⟩⟩
  have hf : Function.Injective f := fun x y h => funext fun i =>
    Fin.ext (congrArg (fun z : jetExponents U n s => (z.val i).val) h)
  simpa using Fintype.card_le_of_injective f hf

end Packet

/-- The deeper jet and the discarded-thickness packet have comparable
sizes at the chosen two depths, uniformly in the truncation length. -/
theorem jet_packet_scale (m n : ℕ) {ε R : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2)
    (hR : 8*(m+1:ℝ)/ε ≤ R) (hn : R ≤ n) :
    let t := ⌊(1-ε/2)*R⌋₊
    let s := ⌊(1-ε)*R⌋₊
    s ≤ t ∧ t ≤ n ∧
    (ε/(8*(m+1:ℝ)))^(m+1) * ((jetExponents (Var m) n t).card : ℝ) ≤
      ((jetExponents (Var m) n (t-s+1)).card : ℝ) := by
  let r := m+1
  let t := ⌊(1-ε/2)*R⌋₊
  let s := ⌊(1-ε)*R⌋₊
  let Q := (t-s)/r
  have hr : (0:ℝ) < r := by positivity
  have hRpos : 0 < R := (by positivity : 0 < 8*(m+1:ℝ)/ε).trans_le hR
  have hεR : 8*(r:ℝ) ≤ ε*R := by
    have he := (div_le_iff₀ hε).mp hR
    simpa [r,mul_comm] using he
  have hst : s ≤ t := Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hRpos.le)
  have ht : (t:ℝ) ≤ R :=
    (Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1-ε/2) hRpos.le)).trans
      (mul_le_of_le_one_left hRpos.le (by linarith))
  have htn : t ≤ n := by exact_mod_cast ht.trans hn
  have htlo : (1-ε/2)*R-1 ≤ (t:ℝ) := by linarith [Nat.lt_floor_add_one ((1-ε/2)*R)]
  have hshi : (s:ℝ) ≤ (1-ε)*R := Nat.floor_le (mul_nonneg (by linarith) hRpos.le)
  have hts : ε*R/4 ≤ ((t-s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hst]
    have hr₁ : (1:ℝ) ≤ r := by dsimp [r]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith only [htlo,hshi,hεR,hr₁]
  have hQn : Q ≤ n := (Nat.div_le_self _ _).trans ((Nat.sub_le t s).trans htn)
  have hQsum : r*Q ≤ t-s := by simpa [Q,Nat.mul_comm] using Nat.div_mul_le_self (t-s) r
  have hlQ : ε*R/(8*(r:ℝ)) ≤ (Q:ℝ) := by
    have he : t-s < (Q+1)*r := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (Nat.lt_succ_self Q)
    have he' : ((t-s : ℕ) : ℝ) ≤ ((Q:ℝ)+1)*(r:ℝ) := by exact_mod_cast he.le
    apply (div_le_iff₀ (by positivity : 0 < 8*(r:ℝ))).mpr
    nlinarith only [hεR,hts,he']
  have hCardU : ((jetExponents (Var m) n t).card : ℝ) ≤ R^r := by
    have he := jetExponents_upper (U := Var m) (n := n) t
    rw [var_card] at he
    have hcast : ((jetExponents (Var m) n t).card : ℝ) ≤ (t:ℝ)^r := by exact_mod_cast he
    exact hcast.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _)
  have hCardL : (Q:ℝ)^r ≤ ((jetExponents (Var m) n (t-s+1)).card : ℝ) := by
    have h := jetExponents_lower (U := Var m) (s := t-s+1) hQn (by
      rw [var_card]; exact Nat.lt_succ_of_le hQsum)
    rw [var_card] at h
    exact_mod_cast h
  refine ⟨hst,htn,?_⟩
  let a := ε/(8*(r:ℝ))
  have ha : 0 ≤ a := by positivity
  rw [← show (r:ℝ) = (m:ℝ)+1 by dsimp [r]; simp]
  change a^r * ((jetExponents (Var m) n t).card : ℝ) ≤ _
  calc
    _ ≤ a^r * R^r := mul_le_mul_of_nonneg_left hCardU (pow_nonneg ha _)
    _ = (a*R)^r := (mul_pow _ _ _).symm
    _ ≤ (Q:ℝ)^r := pow_le_pow_left₀ (mul_nonneg ha hRpos.le)
      (by simpa only [a,div_mul_eq_mul_div] using hlQ) _
    _ ≤ _ := hCardL

end HilbertQuarter.Mesh
