import MeshJetScales

/-! # Uniform punctual chart rigidity from the strict scalar mesh -/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.Mesh
open Box Finset Branch Monomial ChartRing ChartPoints MatrixChart Jets Lower
attribute [local instance] varType

private theorem mass_half {I : Type} [Fintype I] [DecidableEq I] {a : I → Slope}
    {side : I → Bool} {b : ℝ} (h : mass a side univ ≤ b / Real.sqrt 2) :
    mass a side univ / Real.sqrt 2 ≤ b/2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  exact (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq (by rw [div_div,hsq])

/-- A punctual chart whose parameter count is sufficiently close to the
sharp dimension has at least `(1-ε)e` independent generator jets at depth
`floor ((1-ε)R)`, with the original chart's variable actions. All cutoffs
are chosen before the rank, length, and field. -/
theorem uniform_punctual_rigidity_up_to {m : ℕ} (hm : 2 ≤ m) (hMesh : StrictScalarMesh m)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H₀ : ℕ, ∀ e n : ℕ, 0 < e → H₀*e ≤ n → ∀ hn0 : 0 < n,
      ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (L : Frame m e) [Finite (Col L)],
      ∀ (_hL : Valid L n) (x : Cell L → F),
        ∀ hx : Normal L n true (ops L x) (generators L x),
          (1-ζ)*rankDimension m e n ≤ ((Parameters.count K x).toNat : ℝ) →
          ∀ s : ℕ, s ≤ ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊ →
          let _ : NeZero n := ⟨hn0.ne'⟩
          s ≤ n ∧ ∃ P : Finset (Fin e),
            (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
            Function.Injective (chartPositionJetMap L hx P s) ∧
            ∀ i v, chartPositionJetMap L hx P s (positionAction P s i v) =
              chartJetAction L x s i (chartPositionJetMap L hx P s v) := by
  let r := m+1
  let D := r*4
  let _ : NeZero D := ⟨by dsimp [D,r]; omega⟩
  let η := ε/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₁ : η < 1 := by dsimp [η]; linarith
  have hηhalf : η ≤ 1/2 := by dsimp [η]; linarith
  obtain ⟨a,ha,hStrict⟩ := hMesh hη hηhalf
  let gap := positionGap m η a
  have hgap : 0 < gap := positionGap_pos (by omega) hη hη₁ ha
  let γ := (ε/(8*(m+1:ℝ)))^r
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let τ := min (ε*gap*γ/4) (1/4)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1/4 := min_le_right _ _
  have hτg : 2*τ ≤ ε*gap*γ := by
    have h := min_le_left (ε*gap*γ/4) (1/4:ℝ)
    dsimp [τ]
    nlinarith only [h, mul_nonneg (mul_nonneg hε.le hgap.le) hγ.le]
  let δ := τ/2
  have hδ : 0 < δ := half_pos hτ
  obtain ⟨Hmesh,hHmesh⟩ := hStrict hδ
  let A := smallCost (Var m) D Hmesh / Real.sqrt 2
  have hA : 0 ≤ A := by dsimp [A,smallCost]; positivity
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max (2*A*(fac m:ℝ)/δ) 1)
  obtain ⟨k,hk⟩ := exists_nat_gt (4*(fac m:ℝ)^2/τ)
  let Rmin := 8*(m+1:ℝ)/ε
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (max (fac r : ℝ) (max (Rmin^r) (2*(Hmesh : ℝ))))
  let G := k^12*gridFactor D r^3
  let H₀ := N₀ + Q^3 + G + 1
  refine ⟨τ/2,half_pos hτ,H₀,?_⟩
  intro e n he hHuge hn0 K F _ _ _ L _ hL x hx hNear s hs
  let H := (n : ℝ)/e
  let R := baseRadius m H
  let t := ⌊(1-ε/2)*R⌋₊
  let s₀ := ⌊(1-ε)*R⌋₊
  let C := baseArea m H/2
  have hne : e ≤ n := (Nat.le_mul_of_pos_left e (by dsimp [H₀]; omega)).trans hHuge
  let _ : NeZero n := ⟨hn0.ne'⟩
  have hH : 0 < H := div_pos (Nat.cast_pos.mpr hn0) (Nat.cast_pos.mpr he)
  have hHn : H ≤ n := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast he)
  have hN₀H : (N₀:ℝ) ≤ H := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<e)).mpr
    exact_mod_cast (Nat.mul_le_mul_right e (by dsimp [H₀]; omega : N₀ ≤ H₀)).trans hHuge
  have hHlarge := hN₀.trans hN₀H
  have hRmin : Rmin ≤ R := baseRadius_ge hH.le ((le_max_left _ _).trans ((le_max_right _ _).trans hHlarge))
  have hRn : R ≤ n := (baseRadius_le (by omega) ((le_max_left _ _).trans hHlarge)).trans hHn
  obtain ⟨hs₀t,htn,hpacket₀⟩ := jet_packet_scale m n hε hε₁ hRmin hRn
  have hst : s ≤ t := hs.trans hs₀t
  have hcard_le : (jetExponents (Var m) n (t-s₀+1)).card ≤ (jetExponents (Var m) n (t-s+1)).card := by
    apply Finset.card_le_card
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hb).2.trans_le
      (Nat.add_le_add_right (Nat.sub_le_sub_left hs t) 1)⟩
  have hpacket : γ * ((jetExponents (Var m) n t).card : ℝ) ≤
      ((jetExponents (Var m) n (t-s+1)).card : ℝ) := hpacket₀.trans (by exact_mod_cast hcard_le)
  refine ⟨hst.trans htn, ?_⟩
  have hC : 0 < C := half_pos (area_pos _ hH)
  have hQpos : 1 ≤ Q := Nat.cast_le.mp ((le_max_right _ (1:ℝ)).trans hQ.le)
  have hQQ : Q^3*e ≤ n := (Nat.mul_le_mul_right e (by dsimp [H₀]; omega : Q^3 ≤ H₀)).trans hHuge
  have hArea := area_absorbs hm he hQpos hQQ
  have hA' : A ≤ δ*C := by
    have h1 := (div_le_iff₀ hδ).mp
      ((le_max_left _ (1:ℝ)).trans hQ.le : 2*A*(fac m:ℝ)/δ ≤ (Q:ℝ))
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hArea hδ.le)
    have hf : 0 < (fac m:ℝ) := by exact_mod_cast fac_pos m
    apply le_of_mul_le_mul_right _ hf
    unfold C
    nlinarith only [h2]
  have hf : 0 < (fac m:ℝ) := by exact_mod_cast fac_pos m
  have hkpos : 0 < k := Nat.cast_pos.mp
    ((div_pos (by positivity : 0 < 4*(fac m:ℝ)^2) hτ).trans hk)
  have hgrid : G*e ≤ n := (Nat.mul_le_mul_right e (by dsimp [H₀]; omega : G ≤ H₀)).trans hHuge
  let overhead := τ * rankDimension m e n
  have hNear' : overhead+(1-τ)^2*rankDimension m e n ≤ ((Parameters.count K x).toNat : ℝ) := by
    refine le_trans ?_ hNear
    have heq : τ+(1-τ)^2 ≤ 1-τ/2 := by
      nlinarith only [mul_nonneg hτ.le (show 0 ≤ 1/2-τ by linarith)]
    unfold overhead
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right heq (by unfold rankDimension; positivity)
  have hInput : ∀ (E : Type) [Field E] [Infinite E] [Algebra K E]
      (O : Finset (Idx (Var m) e n)), Down O → Borel E (Box.order m) O → O.card = n →
      (bill D O : ℝ) ≤ overhead ∧
        JetMeshCertificate m e n D t O η a (τ*(e : ℝ)*C) := by
    intro E _ _ _ O hO hB hcard
    have hbill := grid_record_bound O (D := D) (k := k) (by rw [var_card]) hm he hne hcard
      (by simpa only [var_card,G,r] using hgrid)
    have hbill' : (bill D O : ℝ) ≤ overhead := by
      have hK := (div_le_iff₀ hτ).mp hk.le
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hkpos : (0 : ℝ)<k)
      have hN : 0 ≤ rankDimension m e n := by unfold rankDimension; positivity
      exact hbill.trans (by
        unfold overhead
        convert mul_le_mul_of_nonneg_right hK hN using 1
        ring)
    refine ⟨hbill', ?_⟩
    let err (i : Fin e) := δ*baseArea m (size O i)/2 + A
    refine ⟨err, ?_, fun i => ?_⟩
    · have hAreaSum := aggregate_area m he (size O)
      rw [← Nat.cast_sum,size_sum,hcard] at hAreaSum
      change (∑ i, baseArea m (size O i)) ≤ (e:ℝ)*baseArea m H at hAreaSum
      unfold err
      simp_rw [div_eq_mul_inv]
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
        card_univ, Fintype.card_fin]
      rw [← div_eq_mul_inv]
      have ha := mul_le_mul_of_nonneg_left hAreaSum hδ.le
      have hb := mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg e : 0≤(e:ℝ))
      dsimp [C,δ] at *
      nlinarith only [ha,hb]
    · by_cases hlarge : Hmesh ≤ size O i
      · obtain ⟨J,_,_,P,B,hb,hbs⟩ := hHmesh E e n O hcard.le hO hB i hlarge
        refine ⟨J,inferInstance,inferInstance,P,B,?_ ,?_⟩
        · have h0 := mass_half hb
          dsimp [err]
          linarith only [h0,hA]
        · intro hbad hlo _
          have hSize : (1-ε/8)*H ≤ (size O i : ℝ) := (le_div_iff₀ hH).mp hlo
          have hmissing := missingLow_of_failed O hε hε₁ hH.le hSize hbad
          have h0 := mass_half (hbs hmissing)
          dsimp [err]
          have h0' := mul_nonneg hδ.le (area_nonneg m (Nat.cast_nonneg (size O i)))
          linarith only [h0,hA,h0']
      · obtain ⟨P,B,hB⟩ := small_plan (D := D) (by rw [var_card]; omega : 2 ≤ Fintype.card (Var m))
          hO (show size O i ≤ Hmesh by omega)
        refine ⟨Unit,inferInstance,inferInstance,P,B,?_ ,?_⟩
        · have hh := div_le_div_of_nonneg_right hB (Real.sqrt_nonneg 2)
          have h0 := area_nonneg m (Nat.cast_nonneg (size O i))
          have h1 := mul_nonneg hδ.le h0
          dsimp [A,err] at hh ⊢
          linarith only [hh,h0,h1]
        · intro _ hlo _
          have hhalf : (1:ℝ)/2 ≤ 1-η := by dsimp [η]; linarith
          have hmean : (2:ℝ)*Hmesh ≤ H :=
            (le_max_right _ _).trans ((le_max_right _ _).trans hHlarge)
          have hSize : (1-η)*H ≤ (size O i : ℝ) := (le_div_iff₀ hH).mp hlo
          have hh := mul_le_mul_of_nonneg_right hhalf hH.le
          have heq : (Hmesh : ℝ) ≤ size O i := by linarith only [hmean,hSize,hh]
          exact (hlarge (by exact_mod_cast heq)).elim
  let Δ := e*(jetExponents (Var m) n t).card - Module.finrank F (ChartJet L x t)
  have hdef : gap*C*(Δ:ℝ) ≤ (τ*(e:ℝ)*C + τ*(e:ℝ)*C) * ((jetExponents (Var m) n t).card : ℝ) :=
    chart_jet_defect_from_mesh hL hx (by omega) he t hη hη₁ ha (by linarith) hNear' hInput
  let N := (jetExponents (Var m) n (t-s+1)).card
  have hbound : (Δ:ℝ) ≤ ε*(e:ℝ)*(N:ℝ) := by
    apply le_of_mul_le_mul_left _ (mul_pos hgap hC)
    calc
      _ ≤ (τ*(e:ℝ)*C + τ*(e:ℝ)*C) * ((jetExponents (Var m) n t).card : ℝ) := hdef
      _ ≤ ((ε*gap*γ)*(e:ℝ)*C)*((jetExponents (Var m) n t).card : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hτg
          (by positivity : 0 ≤ (e:ℝ)*C*((jetExponents (Var m) n t).card:ℝ))
        nlinarith only [h]
      _ = (gap*C)*(ε*(e:ℝ))*(γ*((jetExponents (Var m) n t).card : ℝ)) := by ring
      _ ≤ (gap*C)*(ε*(e:ℝ))*(N:ℝ) :=
        mul_le_mul_of_nonneg_left hpacket (by positivity)
      _ = _ := by ring
  have hdiv : ((Δ/N : ℕ) : ℝ) ≤ ε*(e:ℝ) := by
    by_cases hN : N = 0
    · simp [hN, mul_nonneg hε.le (Nat.cast_nonneg e)]
    · have hm := (Nat.div_mul_le_self Δ N)
      have hm' : ((Δ/N : ℕ) : ℝ)*(N:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hm
      exact le_of_mul_le_mul_right (hm'.trans hbound) (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have hdive : Δ/N ≤ e := by
    exact_mod_cast hdiv.trans (mul_le_of_le_one_left (Nat.cast_nonneg e) (by linarith))
  obtain ⟨P,hP,hinj,hInter⟩ := chart_positions_of_defect hL hx hst htn (show Δ ≤ Δ from le_rfl)
  refine ⟨P,?_,hinj,hInter⟩
  have hP' : (e:ℝ)-((Δ/N : ℕ) : ℝ) ≤ P.card := by
    rw [← Nat.cast_sub hdive]
    exact_mod_cast hP
  nlinarith only [hP',hdiv]

/-- The uniform punctual statement at the largest allowed depth. -/
theorem uniform_punctual_rigidity {m : ℕ} (hm : 2 ≤ m) (hMesh : StrictScalarMesh m)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1/2) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ H₀ : ℕ, ∀ e n : ℕ, 0 < e → H₀*e ≤ n → ∀ hn0 : 0 < n,
      ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (L : Frame m e) [Finite (Col L)],
      ∀ (_hL : Valid L n) (x : Cell L → F),
        ∀ hx : Normal L n true (ops L x) (generators L x),
          (1-ζ)*rankDimension m e n ≤ ((Parameters.count K x).toNat : ℝ) →
          let s := ⌊(1-ε)*baseRadius m ((n : ℝ)/e)⌋₊
          let _ : NeZero n := ⟨hn0.ne'⟩
          ∃ P : Finset (Fin e),
            (1-ε)*(e : ℝ) ≤ (P.card : ℝ) ∧
            Function.Injective (chartPositionJetMap L hx P s) ∧
            ∀ i v, chartPositionJetMap L hx P s (positionAction P s i v) =
              chartJetAction L x s i (chartPositionJetMap L hx P s v) := by
  obtain ⟨ζ,hζ,H₀,h⟩ := uniform_punctual_rigidity_up_to hm hMesh hε hε₁
  exact ⟨ζ,hζ,H₀,fun e n he hn hn0 K F _ _ _ L _ hL x hx hnear =>
    (h e n he hn hn0 K F L hL x hx hnear _ le_rfl).2⟩

end HilbertQuarter.Mesh
