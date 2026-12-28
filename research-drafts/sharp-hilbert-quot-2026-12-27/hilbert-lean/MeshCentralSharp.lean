import MeshSelected
import MeshCentralToUpper
import MeshCentralScales
import MeshStrictScalar
import MeshCentralRigidity

/-!
# Constructing the sharp central subdivision
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Box Finset Branch Monomial ChartRing Lower Staircase CentralReady MeshOptimize MeshRigidity
open scoped Classical
attribute [local instance] varType

def assignmentLoss (m : ℕ) (ε : ℝ) : ℝ :=
  (rigidityLoss m ε)^2/(4*((m+1:ℕ):ℝ))

theorem assignmentLoss_pos {m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < assignmentLoss m ε := by
  have h := rigidityLoss_pos m hε
  unfold assignmentLoss
  positivity

theorem assignmentLoss_le_one {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    assignmentLoss m ε ≤ 1 := by
  have h : (rigidityLoss m ε)^2 ≤ 1 :=
    pow_le_one₀ (by unfold rigidityLoss; positivity) ((rigidityLoss_le_half m hε hε').trans (by norm_num))
  unfold assignmentLoss
  apply (div_le_one (by positivity)).mpr
  have hm : (1:ℝ) ≤ (m+1:ℕ) := by exact_mod_cast Nat.succ_pos m
  linarith only [h,hm]

set_option maxHeartbeats 2500000 in
theorem central_estimate_core {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (T : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : ℕ,
      ∀ (E : Type) [Field E] [Infinite E] (e n : ℕ)
        (O : Finset (Idx (Var m) e n)), O.card ≤ n → Down O → Borel E (Box.order m) O →
        ∀ j : Fin e, H ≤ size O j →
        let b := scaleIndex m (size O j)
        ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
          (P : Cells J (inside (Fib (band O (grid ((m+1)*4) O)) j) b T)) (D : P.Data),
          mass D.slopes D.side univ ≤ (1+δ)*baseArea m (size O j)/Real.sqrt 2 ∧
          ((∀ b : ℕ, T+1 ≤ b →
            (rootOrigin b T : ℝ)+1 ≤ rigidityMargin m ε*(2:ℝ)^b) →
            MissingLow O j ε →
            mass D.slopes D.side univ ≤
              (1-assignmentLoss m ε/4)*baseArea m (size O j)/Real.sqrt 2) := by
  obtain ⟨p,q,rfl,hp,hq⟩ := balanced_groups hm
  let m := p+(q+1)
  let u := Box.order m
  let D := (m+1)*4
  let _ : NeZero D := ⟨by unfold D; omega⟩
  let a := assignmentLoss m ε
  let ζ := rigidityLoss m ε
  let μgap := rigidityMargin m ε
  have hζ : 0 < ζ := rigidityLoss_pos m hε
  have hζ' : ζ ≤ 1/2 := rigidityLoss_le_half m hε.le (by linarith)
  have ha : 0 < a := assignmentLoss_pos hε
  have ha₁ : a ≤ 1 := assignmentLoss_le_one hε.le (by linarith)
  have hμgap : 0 < μgap := by unfold μgap rigidityMargin; positivity
  let γ := min (min δ 1/64) (min μgap (a/128))
  have hγ : 0 < γ := lt_min (div_pos (lt_min hδ (by norm_num)) (by norm_num))
    (lt_min hμgap (by positivity))
  have hγsmall : γ ≤ 1/3 :=
    ((min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right δ 1) (by norm_num))).trans (by norm_num)
  have hγone : γ ≤ 1 := by linarith only [hγsmall]
  have hγδ : 31*γ ≤ δ := by
    have h := (min_le_left _ _ : γ ≤ min δ 1/64).trans
      (div_le_div_of_nonneg_right (min_le_left δ 1) (by norm_num : 0 ≤ (64:ℝ)))
    linarith only [h,hγ]
  have hγmargin : γ ≤ μgap := (min_le_right _ _).trans (min_le_left _ _)
  have hγloss : γ ≤ a/128 := (min_le_right _ _).trans (min_le_right _ _)
  let Q := (2:ℝ)^(T*m)*(fac m : ℝ)
  have hQ : 0 < Q := by
    have hf : 0 < (fac m : ℝ) := Nat.cast_pos.mpr (fac_pos m)
    unfold Q
    positivity
  obtain ⟨β,hβ,hβ1,hβcost⟩ := discard_tolerance m T hγ
  let M := (m:ℝ)*rootHeightFactor m T
  obtain ⟨B,hB,hMB⟩ := central_parent_bound (M := M) hβ
  obtain ⟨Flat⟩ := central_flat_scales m (div_pos hγ hQ)
  have hM₀ : 1 ≤ B+2 := by linarith
  obtain ⟨pad,hpad,hpadcost⟩ := surplus_tolerance (m := m) (by omega)
    (show 0 < γ / (B+2+1) by positivity)
  obtain ⟨Pos⟩ := central_positive_scales (m := m) (by omega) Flat.positiveμ Flat.unitμ hB hγ hpad
  let κ := min Flat.κ Pos.κ
  have hκ : 0 < κ := lt_min Flat.positiveκ Pos.posκ
  obtain ⟨Knob⟩ := central_knobs m T Pos.K₀ (lt_of_lt_of_le zero_lt_one hB) hβ hκ hγ hMB
  let A := Knob.j₀+Knob.J
  let k := 2^Knob.ℓ
  let d := denominator Pos.s
  let Np := numeratorCap Pos.s B γ
  let F := (positiveFee d Np : ℝ)
  let C₀ := max ((Np+F/d)/γ) (2*(F/d)/γ^2)
  obtain ⟨S₀,hS₀⟩ := area_eventually (m := m) (by omega) C₀
  obtain ⟨b₀,hsel⟩ := root_select u D T Knob.ℓ Knob.j₀ Knob.J Knob.r Knob.positiver
    Knob.children Knob.positiveJ (lt_of_lt_of_le zero_lt_one hB) Knob.positiveη
  let b₁ := max b₀ (max (T+2) (max (Knob.ℓ*A + max (Pos.s+1) (max Pos.P₀ Flat.P₀))
    (max (rootHeightFactor m (T+1)+2^(T+2)+1) (4*fac (m+1)))))
  obtain ⟨S₁,hS₁⟩ := scale_eventually m b₁
  refine ⟨max 1 (max S₀ S₁),?_⟩
  intro K _ _ e n O hon ho hb pos hpos
  let h := size O pos
  let b := scaleIndex m h
  have hh : 0 < h := by omega
  have hcard : h ≤ n := (card_le_card (filter_subset _ _)).trans hon
  have hArea := hS₀ h (((le_max_left _ _).trans (le_max_right _ _)).trans hpos)
  obtain ⟨hb₁,hbN⟩ := hS₁ h (((le_max_right _ _).trans (le_max_right _ _)).trans hpos)
  change b₁ ≤ b at hb₁
  change b₁ ≤ 2^b at hbN
  have hbbase : b₀ ≤ b := (le_max_left _ _ : b₀ ≤ b₁).trans hb₁
  have hbT : T+2 ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _ : _ ≤ b₁).trans hb₁)
  have hbDepth : Knob.ℓ*A + max (Pos.s+1) (max Pos.P₀ Flat.P₀) ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _ : _ ≤ b₁).trans hb₁))
  have hbA : Knob.ℓ*A ≤ b := (Nat.le_add_right _ _).trans hbDepth
  have hbRoom : rootHeightFactor m (T+1)+2^(T+2)+1 ≤ 2^b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _ : _ ≤ b₁).trans hbN)))
  have hbFac : 4*fac (m+1) ≤ 2^b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _ : _ ≤ b₁).trans hbN)))
  have hsize := scaleSide_pow (m := m) hh
  have hUpper : h ≤ (2*2^b)^(m+1) := hsize.2.le
  obtain ⟨j,hj₀,hj,C,cr,cp,cρ,cρL,cB,cfit,cerr,cbad⟩ :=
    hsel b hbbase ho pos hUpper
  let L := lastWidth b T Knob.ℓ A
  let w := width A k L (j+1)
  let P := k*w
  let H := simplexArea m (meshRadius m h γ)
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := by unfold L lastWidth; positivity
  have hw : 0 < w := hL.trans_le (width_last A k L _ hk)
  have hP : 0 < P := Nat.mul_pos hk hw
  have hδ' := radius_area_le (m := m) (h := h) hγ.le hγsmall
  have hRoom : rootHeightFactor m (T+1)*2^b + 2^(T+2)*2^b < n :=
    root_large (m := m) (b := b) (T := T+1) (by omega) hbRoom
      (hsize.1.trans hcard)
  have hRoot : rootOrigin b T + rootSpan b T < n :=
    root_horizontal_trunc ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : T+1 ≤ T+2))).trans_lt
      (lt_of_le_of_lt (Nat.le_add_left _ _) hRoom))
  have hWidth : k^j*P = rootSpan b T := by
    unfold P w
    rw [← width_split hj,width_refine _ _ _ _ hj.le]
    unfold k L lastWidth
    exact width_power b T _ _ (hbA.trans (Nat.le_add_right _ _))
  have hLw : L ≤ w := width_last A k L _ hk
  have hwP : w ≤ P := Nat.le_mul_of_pos_left _ hk
  have hRhow : Knob.r*C.radius ≤ w := cρL.trans hLw
  have hρw : C.radius ≤ w := (Nat.le_mul_of_pos_left _ Knob.positiver).trans hRhow
  have hErr0 : 0 ≤ C.err := by
    have hη := Knob.positiveη
    have hB0 := lt_of_lt_of_le zero_lt_one hB
    rw [cerr]
    positivity
  have hErr : C.err ≤ κ*(P:ℝ) := by
    rw [cerr]
    exact err_relative hk (by simpa [k,Nat.cast_pow,Nat.cast_ofNat] using Knob.fit)
  have hRad : (C.radius : ℝ) ≤ κ*(P:ℝ) := (Knob.radius_le hRhow).2
  have hPPos : Pos.P₀ ≤ P :=
    (width_floor b T Knob.ℓ A (j+1) Pos.P₀
      ((Nat.add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _).trans hbDepth)).trans hwP
  have hPFlat : Flat.P₀ ≤ P :=
    (width_floor b T Knob.ℓ A (j+1) Flat.P₀
      ((Nat.add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) _).trans hbDepth)).trans hwP
  obtain ⟨Rflat,hRflat,hthin,hFlat⟩ := Flat.choose_ready C hPFlat hErr0
    (hErr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg P)))
    (hRad.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg P)))
  have hgrid (i : Fin m) : C.layout.root i+k^j*P ≤ n := by
    rw [cr,hWidth]
    exact hRoot.le
  have hOrigin (l : Parent m k j) (i : Fin m) :
      rootOrigin b T ≤ C.layout.parentOrigin l i := by
    rw [← congrFun cr i]
    unfold CentralLayout.parentOrigin child
    exact Nat.le_add_right _ _
  have hcap (l : C.PositiveParents Flat.μ) :
      height u O pos (fun i => C.layout.parentOrigin l.val i+P/2)+P/8 < n := by
    have hr0 := (root_shift hbT (ρ := 0) (Nat.zero_le _)).1
    rw [Nat.sub_zero] at hr0
    have hg := root_height u ho hbT hUpper (j := pos)
      (fun i => C.layout.parentOrigin l.val i+P/2)
      (fun i => hr0.trans ((hOrigin l.val i).trans (Nat.le_add_right _ _)))
    have hPr : P ≤ rootSpan b T := hWidth ▸ Nat.le_mul_of_pos_left P (pow_pos hk _)
    have hW : rootSpan b T ≤ 2^(T+2)*2^b :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.add_le_add hg ((Nat.div_le_self _ _).trans (hPr.trans hW))).trans_lt hRoom
  have hmean (l : C.PositiveParents Flat.μ) :
      C.fit l.val = fun i => slope (fun x => (height u O pos x:ℝ)) P (C.layout.parentOrigin l.val) i := by
    rw [cfit l.val l.property.1]
    unfold cubeSlopes
    rw [origin_eq_child _ _ _ _ hj.le, width_split hj, ← cr]
    rfl
  have hdiv : d ∣ P :=
    dvd_mul_of_dvd_right
      (last_width_divides b T Knob.ℓ A (Pos.s+1) (j+1)
        ((Nat.add_le_add_left (le_max_left _ _) _).trans hbDepth)) _
  have hWidthRoot : (P:ℝ) ≤ γ*((rootOrigin b T:ℝ)+1) := by
    apply (div_le_iff₀ (by positivity)).mp
    unfold P w
    rw [← width_split hj]
    change (width A (2^Knob.ℓ) (2^(b+T-Knob.ℓ*A)) j:ℝ)/(rootOrigin b T+1) ≤ γ
    exact (root_parent_fraction b T Knob.ℓ A j (by omega) hj.le
        (hbA.trans (Nat.le_add_right _ _))).le.trans (Knob.relative_le hj₀)
  have hWidthFrac (l : C.PositiveParents Flat.μ) (i : Fin m) :
      (P:ℝ) ≤ γ*((C.layout.parentOrigin l.val i:ℝ)+1) := by
    apply hWidthRoot.trans
    apply mul_le_mul_of_nonneg_left _ hγ.le
    exact add_le_add_left (Nat.cast_le.mpr (hOrigin l.val i)) _
  let Hbad := (rootHeightFactor m (T+1):ℝ)*2^b
  have hbadRoot (i : Fin m) : rootOrigin b (T+1) ≤ C.badBase i := by
    simp only [CentralReady.badBase,cr]
    exact (root_shift hbT cρ).1
  have hHbad (x y : Fin m → ℕ) (hx : C.badBase ≤ x) (_hy : C.badBase ≤ y) :
      (height u O pos x:ℝ) - height u O pos y ≤ Hbad := by
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    unfold Hbad
    exact_mod_cast root_height u ho hbT hUpper x (fun i => (hbadRoot i).trans (hx i))
  have hβ' : (C.badGrid.card:ℝ)≤((k:ℝ)^(j+1))^m*β := by
    apply C.badGrid_card.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (add_le_add_left cbad _).trans ?_
    have ht : (m:ℝ)*(4/(k:ℝ)) = (4*(m:ℝ))/(2:ℝ)^Knob.ℓ := by
      simp only [k,Nat.cast_pow,Nat.cast_ofNat]
      ring
    rw [ht]
    simpa only [k,M,Nat.cast_pow,Nat.cast_ofNat] using Knob.loss
  have hRvol : 0 < meshRadius m h γ := by
    have hp := (chargeRatio_bounds hγ.le hγsmall).1
    have hh' : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
    have hf : 0 < (fac (m+1):ℝ) := Nat.cast_pos.mpr (fac_pos (m+1))
    unfold meshRadius
    positivity
  obtain ⟨X,hCore,hX,hStrict,hFit⟩ := C.central_instance Pos ho hb cp hp hq
    Flat.positiveμ Flat.unitμ hB hγ.le (by linarith) cB.le hPPos
    (Knob.child_le w Pos.posK) hErr0
    (hErr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg P)))
    (hRad.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg P)))
    hgrid hcap hmean hdiv hγ.le hRvol hWidthFrac (radius_power hγ.le hγsmall).ge
    Rflat hRflat hthin hHbad hβ'
  let CC := (Fintype.card (Core m (fun _ : C.PositiveParents Flat.μ => P) d) : ℝ)
  let Rw := ((k : ℝ)^(j+1)*w)
  let ρ := (1+pad)^m-1
  let A₀ := baseArea m (h:ℝ)
  let sflat := centralFactor m * Rw^m * ((2*Rflat+1:ℕ)/(P:ℝ))
  let sbad := centralFactor m * Rw^m * Real.sqrt β *
    Real.sqrt (β*(1+(2*C.radius+1)/w) + (m : ℝ)*((3*Hbad)/(k : ℝ)^(j+1))/w)
  have hCore' : CC ≤ H/(d:ℝ) := hCore
  have hX' : mass X.slopes X.side univ ≤
      Real.sqrt (2*(H^2/4+((d:ℝ)*Np+F)*CC)) +
      Real.sqrt ((d : ℝ)*Np*(ρ*CC)^2+2*F*(ρ*CC)) + sflat + sbad := hX
  have hRw : Rw = (rootSpan b T:ℝ) := by
    dsimp only [Rw]
    rw [pow_succ,mul_assoc]
    exact_mod_cast hWidth
  have hRA : Rw^m ≤ Q*A₀ := by rw [hRw]; exact root_area T hh
  have hRw0 : 0 < Rw := by
    have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    unfold Rw
    positivity
  have hH : 0 ≤ H := by unfold H simplexArea; positivity
  have hA₀ : 0 ≤ A₀ := area_nonneg m (Nat.cast_nonneg h)
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hNp : 0 ≤ (Np:ℝ) := Nat.cast_nonneg _
  have hd : 0 < (d:ℝ) := by unfold d denominator; positivity
  have hsflat : sflat ≤ γ*A₀ := by
    calc
      _ = (centralFactor m * ((2*Rflat+1:ℕ)/(P:ℝ)))*Rw^m := by unfold sflat; ring
      _ ≤ (γ/Q)*(Q*A₀) := mul_le_mul hFlat hRA (pow_nonneg hRw0.le _) (by positivity)
      _ = _ := by field_simp
  have hsb : Hbad ≤ (rootHeightFactor m (T+1):ℝ)*Rw := by
    unfold Hbad
    rw [hRw]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold rootSpan
    push_cast
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hsbad : sbad ≤ γ*A₀ := by
    have he := bad_normalized (m := m) (W := Rw)
      (show (1:ℝ) ≤ w by exact_mod_cast hw) (Nat.cast_nonneg C.radius)
      (Nat.cast_le.mpr hρw) hRw0 hβ.le hβ1 (Nat.cast_nonneg _) hsb
    have hc : 0 ≤ centralFactor m := by unfold centralFactor rectangleFactor; positivity
    have heq : ((m:ℝ)*((3*Hbad)/(k:ℝ)^(j+1)))/w = (m:ℝ)*(3*Hbad/Rw) := by
      dsimp only [Rw]
      rw [← div_div]
      ring
    calc
      _ ≤ centralFactor m * Rw^m *
          (Real.sqrt β * Real.sqrt (4+3*m*(rootHeightFactor m (T+1):ℝ))) := by
        unfold sbad
        rw [mul_assoc (centralFactor m * Rw^m), heq]
        exact mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ centralFactor m * (Q*A₀) *
          (Real.sqrt β * Real.sqrt (4+3*m*(rootHeightFactor m (T+1):ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRA hc) (by positivity)
      _ = (centralFactor m * Real.sqrt β *
          Real.sqrt (4+3*m*(rootHeightFactor m (T+1):ℝ))*Q)*A₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hβcost hA₀
  have hLH : C₀ ≤ H := hArea.trans hδ'.1
  have hMain : ((d:ℝ)*Np+F)*CC ≤ γ*H^2 := by
    have hN : (Np:ℝ) + F/d ≤ γ*H := by
      have hv := (div_le_iff₀ hγ).mp ((le_max_left _ _ : _ ≤ C₀).trans hLH)
      linarith only [hv]
    calc
      _ ≤ ((d:ℝ)*Np+F)*(H/d) := mul_le_mul_of_nonneg_left hCore' (by positivity)
      _ = ((Np:ℝ)+F/d)*H := by field_simp
      _ ≤ (γ*H)*H := mul_le_mul_of_nonneg_right hN hH
      _ = _ := by ring
  have hSpill : Real.sqrt ((d : ℝ)*Np*(ρ*CC)^2+2*F*(ρ*CC)) ≤ 2*γ*H := by
    have hfee' := (div_le_iff₀ (sq_pos_of_pos hγ)).mp ((le_max_right _ _ : _ ≤ C₀).trans hLH)
    have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    have hρ1 : ρ ≤ 1 := hpadcost.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    exact sqrt_spill hH (Nat.cast_nonneg _) hd hF hNp hM₀
      (numeratorCap_le hB hγ.le hγone)
      (by linarith only [(le_div_iff₀ hd).mp hCore']) hρ0 hγ hpadcost
      (by linarith only [hfee']) hρ1
  refine ⟨CentralLabel m k j,inferInstance,inferInstance,C.cells,X,?_,?_⟩
  · apply hX'.trans
    have hS : 0 < Real.sqrt 2 := Real.sqrt_pos_of_pos (by norm_num)
    calc
      _ ≤ ((1+2*γ)*H/Real.sqrt 2 + 2*γ*H)+γ*A₀+γ*A₀ :=
        add_le_add (add_le_add (add_le_add (sqrt_main hH hγ.le hMain) hSpill) hsflat) hsbad
      _ ≤ ((1+2*γ)*((1+3*γ)*A₀)/Real.sqrt 2 + 2*γ*((1+3*γ)*A₀))+γ*A₀+γ*A₀ := by
        gcongr
        · exact hδ'.2
        · exact hδ'.2
      _ ≤ (1+31*γ)*A₀/Real.sqrt 2 := total_central_factor hγ.le hγone hA₀
      _ ≤ (1+δ)*A₀/Real.sqrt 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hγδ]) hA₀) hS.le
  · intro hTrim hMissing
    obtain ⟨x,hxpos,hxnot,hxdeg⟩ := hMissing
    have hN : (2:ℝ)^b ≤ meshRadius m h γ := by
      simpa only [scaleSide,Nat.cast_pow,Nat.cast_ofNat] using radius_side hh hγ.le hγsmall
    have hU : meshRadius m h γ ≤ n :=
      radius_le_length hh (by omega) hcard hbFac hγ.le hγsmall
    have htrim := (hTrim b (by omega : T+1 ≤ b)).trans (mul_le_mul_of_nonneg_left hN hμgap.le)
    have hRootSmall (i : Fin m) : (C.layout.root i : ℝ) ≤ μgap*meshRadius m h γ := by
      rw [cr]
      exact (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 from zero_le_one)).trans htrim
    have hPsmall : (P:ℝ) ≤ μgap*meshRadius m h γ := by
      have hs : (rootOrigin b T : ℝ)+1 ≤ (2:ℝ)^b := by
        rw [origin_fraction (by omega : T+1 ≤ b)]
        exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      exact hWidthRoot.trans (mul_le_mul hγmargin (hs.trans hN)
        (by positivity) hμgap.le)
    have hmissing' : (Box.degree x : ℝ) ≤ (1-ε)*meshRadius m h γ :=
      hxdeg.trans (mul_le_mul_of_nonneg_left (radius_zero_le hγ.le hγsmall) (by linarith))
    have hgap : (d:ℝ)*CC ≤ (1-ζ)*H :=
      C.central_rigidity_area (p := p) (q := q+1) Flat.μ ho (by omega)
        hmean hgrid hdiv hε hRvol hU hγ.le hγ.le (by linarith)
        hγmargin hRootSmall hPsmall hWidthFrac hFit (radius_power hγ.le hγsmall).ge
        hxpos hxnot hmissing'
    have hround : (d:ℝ)*Np*CC ≤ a*H^2/4 := by
      have hh : γ*H^2 ≤ (a/128)*H^2 :=
        mul_le_mul_of_nonneg_right hγloss (sq_nonneg _)
      have h1 := mul_nonneg ha.le (sq_nonneg H)
      have h2 := mul_nonneg hF (show 0 ≤ CC from Nat.cast_nonneg _)
      nlinarith only [hMain,hh,h1,h2]
    have hsmallFee : F*CC ≤ γ*H^2 := by
      have h1 := mul_nonneg (mul_nonneg hd.le hNp) (show 0 ≤ CC from Nat.cast_nonneg _)
      nlinarith only [hMain,h1]
    have hT₁ := (hStrict ζ hζ hζ' hgap hround).le
    change _ ≤ Real.sqrt (2*((1-a)^2*H^2/4+F*CC)) +
      Real.sqrt ((d : ℝ)*Np*(ρ*CC)^2+2*F*(ρ*CC)) + sflat + sbad at hT₁
    calc
      _ ≤ (1-a/2)*H/Real.sqrt 2 + 2*γ*H + γ*A₀ + γ*A₀ :=
        hT₁.trans (add_le_add (add_le_add (add_le_add
          (sqrt_strict hH ha.le ha₁ hγloss hsmallFee) hSpill) hsflat) hsbad)
      _ ≤ (1-a/2)*((1+3*γ)*A₀)/Real.sqrt 2 + 2*γ*((1+3*γ)*A₀) + γ*A₀ + γ*A₀ := by
        gcongr
        · linarith
        · exact hδ'.2
        · exact hδ'.2
      _ ≤ (1-a/4)*A₀/Real.sqrt 2 := total_strict_factor hγ.le hγone ha.le hγloss hA₀

theorem central_estimate {m : ℕ} (hm : 2 ≤ m) : CentralEstimate m := by
  intro T _ δ hδ
  obtain ⟨H,hH⟩ := central_estimate_core hm (ε := 1/2) (by norm_num) le_rfl T hδ
  refine ⟨H,?_⟩
  intro E _ _ e n O hon ho hb j hj
  obtain ⟨J,_,_,P,D,hu,_⟩ := hH E e n O hon ho hb j hj
  exact ⟨J,inferInstance,inferInstance,P,D,hu⟩

theorem strict_central_estimate {m : ℕ} (hm : 2 ≤ m) : StrictCentralEstimate m := by
  intro ε hε hε'
  obtain ⟨T₀,hT₀,htrim⟩ := radius_trim_tolerance
    (a := rigidityMargin m ε) (by unfold rigidityMargin; positivity)
  have ha := assignmentLoss_pos (m := m) hε
  refine ⟨T₀,hT₀,assignmentLoss m ε/4,by positivity,?_⟩
  intro T hT δ hδ
  obtain ⟨H,hH⟩ := central_estimate_core hm hε hε' T hδ
  refine ⟨H,?_⟩
  intro E _ _ e n O hon ho hb j hj
  obtain ⟨J,_,_,P,D,hu,hstrict⟩ := hH E e n O hon ho hb j hj
  exact ⟨J,inferInstance,inferInstance,P,D,hu,fun hm => hstrict (fun b hb => htrim hT hb) hm⟩

theorem strict_scalar_mesh {m : ℕ} (hm : 2 ≤ m) : StrictScalarMesh m :=
  strict_central_to_scalar hm (strict_central_estimate hm)

/-- The scalar estimate for the actual sparse band of any Borel staircase,
with a single threshold independent of the field and the frame rank. -/
theorem scalar_mesh {m : ℕ} (hm : 2 ≤ m) : ScalarMesh m :=
  central_to_scalar hm (central_estimate hm)

end HilbertQuarter.Mesh
