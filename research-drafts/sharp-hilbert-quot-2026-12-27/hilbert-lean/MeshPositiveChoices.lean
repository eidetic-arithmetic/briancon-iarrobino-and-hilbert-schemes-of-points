import MeshPositiveBudget
import MeshPositiveParent
import MeshLabelData

/-!
# The two legal branch choices on a rounded positive parent

The least horizontal weight supplies the second weight. The next
horizontal weight supplies the third. Monotonicity of the fitted slopes
gives the corresponding price bounds on the two coordinate groups.
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Branch Box Sample MeshCharge Staircase
open scoped Classical BigOperators

variable {U : Type} {p q : ℕ}

theorem positive_choices (u : U ≃ Fin (p+(q+1)+1)) (s : ℕ)
    (fit : Fin (p+(q+1)) → ℝ) (hfit : Antitone fit)
    (hlow : ∀ i, 1 ≤ fit i) {M : ℝ} (hmax : ∀ i, fit i ≤ M)
    (hp : 0 < p) :
    let d : ℕ := 2^(s+1)
    ∃ a b : Slope,
      a.d = d ∧ b.d = d ∧ d ≤ a.a ∧ d ≤ b.a ∧
      (a.a : ℝ) ≤ (d : ℝ)*M+1 ∧ (b.a : ℝ) ≤ (d : ℝ)*M+1 ∧
      (∀ side : Bool, Allowed (integralWeights u d fit) (if side then a else b) side) ∧
      (∀ i : Fin p, (a.a : ℝ)/d ≤ fit (Fin.castAdd (q+1) i) + 1/(d : ℝ)) ∧
      (∀ i : Fin (q+1), (b.a : ℝ)/d ≤ fit (Fin.natAdd p i) + 1/(d : ℝ)) := by
  let m := p+(q+1)
  let d : ℕ := 2^(s+1)
  let low : Fin m := ⟨m-1,by dsimp [m]; omega⟩
  let high : Fin m := ⟨m-2,by dsimp [m]; omega⟩
  let N (i : Fin m) := oddNumerator d (max 1 (fit i))
  let a := positiveSlope s (N high) (oddNumerator_odd _ _)
  let b := positiveSlope s (N low) (oddNumerator_odd _ _)
  have hd : 0 < d := by positivity
  have he : Even d := ⟨2^s,by simp [d,pow_succ',two_mul]⟩
  have hlowN (i : Fin m) : d ≤ N i := (oddNumerator_gt he (le_max_left _ _)).le
  have hNon (i : Fin m) : 0 ≤ max 1 (fit i) := zero_le_one.trans (le_max_left _ _)
  have hbnd (i : Fin m) : (N i : ℝ) ≤ (d : ℝ)*fit i+1 := by
    have h := (abs_le.mp (oddNumerator_error d (hNon i))).2
    unfold N
    rw [max_eq_right (hlow i)] at h ⊢
    linarith only [h]
  have hM (i : Fin m) : (N i : ℝ) ≤ (d : ℝ)*M+1 :=
    (hbnd i).trans (add_le_add (mul_le_mul_of_nonneg_left (hmax i) (Nat.cast_nonneg d)) (le_refl _))
  have hlt : high < low := by
    change m-2 < m-1
    dsimp [m]
    omega
  have hN : N low ≤ N high :=
    oddNumerator_mono d (max_le_max_left _ (hfit hlt.le))
  have hAllowed (side : Bool) : Allowed (integralWeights u d fit) (if side then a else b) side := by
    let w := integralWeights u d fit
    let j := u.symm (Fin.last m)
    let k₁ := u.symm low.castSucc
    let k₂ := u.symm high.castSucc
    have hj₁ : j ≠ k₁ := u.symm.injective.ne (Fin.castSucc_ne_last low).symm
    have hj₂ : j ≠ k₂ := u.symm.injective.ne (Fin.castSucc_ne_last high).symm
    have hk : k₁ ≠ k₂ := u.symm.injective.ne ((Fin.castSucc_injective m).ne hlt.ne')
    have hwj : w j = d := integralWeights_last u d fit
    have hw₁ : w k₁ = N low := integralWeights_base u d fit low
    have hw₂ : w k₂ = N high := integralWeights_base u d fit high
    have hwlo : w j ≤ w k₁ := by rw [hwj,hw₁]; exact hlowN low
    have hword : w k₁ ≤ w k₂ := by rw [hw₁,hw₂]; exact hN
    have ht := positiveSlope_allowed w hj₁ hj₂ hk hwj hwlo hword
      (hw₁.symm ▸ oddNumerator_odd d (max 1 (fit low)))
      (hw₂.symm ▸ oddNumerator_odd d (max 1 (fit high))) side
    cases side <;> simpa [w,a,b,hw₁,hw₂] using ht
  have hnorm (i j : Fin m) (hij : i ≤ j) : (N j : ℝ)/d ≤ fit i + 1/(d : ℝ) := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    rw [← mul_div_cancel_left₀ (fit i) hd'.ne',← add_div]
    exact div_le_div_of_nonneg_right
      ((hbnd j).trans (add_le_add (mul_le_mul_of_nonneg_left (hfit hij) hd'.le) (le_refl _))) hd'.le
  refine ⟨a,b,rfl,rfl,hlowN high,hlowN low,hM high,hM low,hAllowed,?_,?_⟩
  · intro i
    apply hnorm
    change i.val ≤ m-2
    have hi := i.isLt
    dsimp [m]
    omega
  · intro i
    apply hnorm
    change p+i.val ≤ m-1
    have hi := i.isLt
    dsimp [m]
    omega

namespace Cells.LabelData
variable {U J : Type} [Fintype U] [DecidableEq J] {m e n : ℕ}
  {t : Finset (Idx U e n)} {P : Cells J t} {l : J}

/-- The geometric slice bound and the joint two-plane choice build the
label used by the scheme certificate. -/
def positiveParent (u : U ≃ Fin (m+1)) (origin : U → ℕ) (s L E : ℕ)
    (k : Fin m) (fit : Fin m → ℝ) (a b : Slope)
    (side : Fin (positiveCopies m L E (2^(s+1))) → Bool)
    {η err c : ℝ} (hη : 0 ≤ η) (hfit : ∀ i, 1-η ≤ fit i)
    (hstrip : ∀ x : t, P.owner x = l →
      |affineValue (Staircase.chartWeights u fit) x.val - c| ≤ err)
    (hbox : ∀ x : t, P.owner x = l → ∀ i, i ≠ u.symm (Fin.last m) →
      origin i ≤ (x.val.2 i).val ∧ (x.val.2 i).val < origin i+L)
    (hbudget : let d : ℕ := 2^(s+1)
      2*(d : ℝ)*err + (m : ℝ)*((1+(d : ℝ)*η)*L) ≤ (d : ℝ)*E)
    (hallowed : ∀ b' : Bool, Allowed (integralWeights u (2^(s+1)) fit) (if b' then a else b) b') :
    P.LabelData l where
  weights := integralWeights u (2^(s+1)) fit
  height := pieceHeight P.terms l (integralWeights u (2^(s+1)) fit)
  copies := positiveCopies m L E (2^(s+1))
  slopes i := if side i then a else b
  side := side
  positive := by
    intro i
    rw [← u.symm_apply_apply i]
    refine Fin.lastCases (motive := fun j => 0 < integralWeights u (2^(s+1)) fit (u.symm j))
      ?_ (fun j => ?_) (u i)
    · simp
    · rw [integralWeights_base]
      unfold oddNumerator
      omega
  fits := (positive_piece u Subtype.val P.owner l origin s L E k fit hη hfit hstrip hbox hbudget).1
  enough := (positive_piece u Subtype.val P.owner l origin s L E k fit hη hfit hstrip hbox hbudget).2
  allowed i := hallowed (side i)

end Cells.LabelData

/-- The upward monotone fit keeps the original two price errors
bounded by the Borel ordering tolerance plus one rounding unit. -/
theorem positive_choices_of_fit (u : U ≃ Fin (p+(q+1)+1)) (s : ℕ)
    (fit : Fin (p+(q+1)) → ℝ) {τ M : ℝ} (hτ : 0 ≤ τ)
    (hlow : ∀ i, 1-τ ≤ fit i) (hmax : ∀ i, fit i ≤ M)
    (horder : ∀ i j, i < j → fit j ≤ fit i+τ) (hp : 0 < p) :
    let d : ℕ := 2^(s+1)
    ∃ out : Fin (p+(q+1)) → ℝ, Antitone out ∧
      (∀ i, 1 ≤ out i ∧ fit i ≤ out i ∧ out i ≤ fit i+τ) ∧
      ∃ a b : Slope,
        a.d = d ∧ b.d = d ∧ d ≤ a.a ∧ d ≤ b.a ∧
        (a.a : ℝ) ≤ (d : ℝ)*(M+τ)+1 ∧ (b.a : ℝ) ≤ (d : ℝ)*(M+τ)+1 ∧
        (∀ side : Bool, Allowed (integralWeights u d out) (if side then a else b) side) ∧
        (∀ i : Fin p, (a.a : ℝ)/d ≤ fit (Fin.castAdd (q+1) i) + (τ+1/(d : ℝ))) ∧
        (∀ i : Fin (q+1), (b.a : ℝ)/d ≤ fit (Fin.natAdd p i) + (τ+1/(d : ℝ))) := by
  obtain ⟨out,hout,hfit⟩ := Staircase.ordered_slopes fit hτ hlow horder
  obtain ⟨a,b,ha,hb,hda,hdb,hMa,hMb,hs,hA,hB⟩ :=
    positive_choices u s out hout (fun i => (hfit i).1)
      (fun i => (hfit i).2.2.trans (add_le_add (hmax i) (le_refl _))) hp
  refine ⟨out,hout,hfit,a,b,ha,hb,hda,hdb,hMa,hMb,hs,?_,?_⟩
  · intro i
    linarith only [hA i,(hfit (Fin.castAdd (q+1) i)).2.2]
  · intro i
    linarith only [hB i,(hfit (Fin.natAdd p i)).2.2]

/-- Changing the slopes while keeping the same anchor widens the strip
only by the diameter times the total coefficient error. -/
theorem fitted_strip_perturb {U : Type} [Fintype U] {m e n : ℕ}
    (u : U ≃ Fin (m+1)) (g : Point (Fin m) → ℝ) (w : ℕ)
    (origin : Point (Fin m)) (fit out : Fin m → ℝ) (b : Idx U e n)
    {τ L err : ℝ} (hfit : ∀ i, |out i-fit i| ≤ τ)
    (hbase : ∀ i, |(base u b i : ℝ) - (origin i : ℝ)| ≤ L)
    (hstrip : |affineValue (Staircase.chartWeights u fit) b -
      Staircase.chartLevel g w origin fit| ≤ err) :
    |affineValue (Staircase.chartWeights u out) b -
      Staircase.chartLevel g w origin out| ≤ err + (m : ℝ)*(τ*L) := by
  rw [Staircase.chart_residual] at hstrip ⊢
  have hdiff : affineHeight g w origin fit (base u b) - affineHeight g w origin out (base u b) =
      ∑ i, ((base u b i : ℝ) - (origin i : ℝ))*(out i-fit i) := by
    simp only [affineHeight,mul_sub,Finset.sum_sub_distrib]
    ring
  have ht : |affineHeight g w origin fit (base u b) - affineHeight g w origin out (base u b)| ≤
      (m : ℝ)*(τ*L) := by
    rw [hdiff]
    calc
      _ ≤ ∑ i, |((base u b i : ℝ) - (origin i : ℝ))*(out i-fit i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, τ*L := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,mul_comm τ L]
        exact mul_le_mul (hbase i) (hfit i) (abs_nonneg _) ((abs_nonneg _).trans (hbase i))
      _ = _ := by simp
  rw [show (last u b : ℝ) - affineHeight g w origin out (base u b) =
    ((last u b : ℝ)-affineHeight g w origin fit (base u b)) +
      (affineHeight g w origin fit (base u b)-affineHeight g w origin out (base u b)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hstrip ht)

section Volume
variable {J : Type} [Fintype J]

/-- The lower bound one on normalized numerators absorbs the price
rounding error into the same weighted volume. -/
theorem cubeVolume_absorbed {p q N : ℕ} {L : J → ℕ} (φ : Lattice p q L ↪ Grid p q N)
    (A B : J → ℕ) (d : ℕ) (hd : 0 < d) (hmin : ∀ j, d ≤ A j ∧ d ≤ B j)
    (v low : J → (Fin p ⊕ Fin q) → ℝ)
    (drop : Lattice p q L → (Fin p ⊕ Fin q) → ℝ)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hη₁ : η < 1)
    (ha : ∀ j i, (A j : ℝ)/d ≤ v j (.inl i)+η)
    (hb : ∀ j i, (B j : ℝ)/d ≤ v j (.inr i)+η)
    (hv : ∀ j i, 0 ≤ v j i) (hdrop : ∀ k i, 0 ≤ drop k i)
    (havg : ∀ j i,
      (Fintype.card (Fin p ⊕ Fin q → Fin (L j)) : ℝ)*v j i = ∑ x, drop ⟨j,x⟩ i)
    (hw : ∀ k i, low k.1 i ≤ (φ k i).val+1 ∧ (φ k i).val+1 ≤ (1+δ)*low k.1 i) :
    cubeVolume φ A B d ≤
      ((1+δ)/(1-η))*(∑ k : Lattice p q L, ∑ i, ((φ k i).val+1 : ℝ)*drop k i) := by
  have hcost := cubeVolume_le φ A B d v low drop hδ ha hb hv hdrop havg hw
  have hMoment : ∑ k : Lattice p q L, ∑ i, ((φ k i).val+1 : ℝ) ≤ cubeVolume φ A B d := by
    unfold cubeVolume
    apply Finset.sum_le_sum
    intro k _
    rw [Fintype.sum_sum_type]
    change MeshCharge.X (φ k)+MeshCharge.Y (φ k) ≤ _
    apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast (hmin k.1).1) ?_)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (hmin k.1).2) ?_)
    · unfold MeshCharge.X
      positivity
    · unfold MeshCharge.Y
      positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith : 0 < 1-η)).mpr
  nlinarith only [hcost,mul_le_mul_of_nonneg_left hMoment hη]

/-- The sum of all right-endpoint weighted drops on disjoint parent
cubes is bounded by the sum over the entire staircase lattice. -/
theorem staircase_cube_drops {U : Type} {p q e n : ℕ} {L : J → ℕ}
    (u : U ≃ Fin (p+q+1)) (O : Finset (Idx U e n)) (hO : Down O) (j : Fin e)
    (φ : Lattice p q L ↪ Grid p q n) :
    let ix : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
    let proj (x : Grid p q n) (i : Fin (p+q)) := (x (ix.symm i)).val
    let g (x : Point (Fin (p+q))) : ℝ := height u O j x
    (∑ k : Lattice p q L, ∑ i, ((φ k i).val+1 : ℝ)*
      (g (proj (φ k)) - g (step (proj (φ k)) (ix i)))) ≤ (↑(p+q) : ℝ)*(size O j : ℝ) := by
  let ix : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let η := Equiv.arrowCongr ix (Equiv.refl (Fin n))
  let g (x : Point (Fin (p+q))) : ℝ := height u O j x
  let f (x : Fin (p+q) → Fin n) (i : Fin (p+q)) : ℝ :=
    ((x i).val+1 : ℝ) * (g (fun l => (x l).val)-g (step (fun l => (x l).val) i))
  have hf (x : Fin (p+q) → Fin n) (i : Fin (p+q)) : 0 ≤ f x i := by
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    have hxy : (fun l => (x l).val) ≤ step (fun l => (x l).val) i := by
      intro l
      by_cases he : l = i
      · subst l
        simp [step]
      · simp [step,he]
    dsimp only [g]
    exact_mod_cast height_antitone u (j := j) hO hxy
  have he (x : Grid p q n) :
      (∑ i, ((x i).val+1 : ℝ)*
        (g (fun l => (x (ix.symm l)).val)-g (step (fun l => (x (ix.symm l)).val) (ix i)))) =
      ∑ i, f (η x) i := by
    apply Fintype.sum_equiv ix
    intro i
    simp [f,η]
  change (∑ k : Lattice p q L, ∑ i, ((φ k i).val+1 : ℝ) *
    (g (fun l => (φ k (ix.symm l)).val)-g (step (fun l => (φ k (ix.symm l)).val) (ix i)))) ≤ _
  simp_rw [he]
  let ψ := φ.trans η.toEmbedding
  calc
    _ = ∑ x ∈ Finset.univ.map ψ, ∑ i, f x i := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ x, ∑ i, f x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
        Finset.sum_nonneg (fun i _ => hf x i))
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ i, (∑ x, f x i) = (size O j : ℝ) from
        fun i => Staircase.weighted_drop (R := ℝ) u (j := j) hO i]
      simp


set_option maxHeartbeats 650000 in
/-- The positive-parent charge for a translated family of full cubes.
A parent width small relative to its right-endpoint weights pays the
averaging allowance, and the remaining volume telescopes globally. -/
theorem staircase_cube_volume {U : Type} {p q e n : ℕ} {L : J → ℕ}
    (u : U ≃ Fin (p+q+1)) (O : Finset (Idx U e n)) (hO : Down O) (j : Fin e)
    (φ : Lattice p q L ↪ Grid p q n) (origin : J → Point (Fin (p+q)))
    (A B : J → ℕ) (d : ℕ) (hd : 0 < d) (hL : ∀ k, 0 < L k)
    (hmin : ∀ k, d ≤ A k ∧ d ≤ B k)
    (hlattice : ∀ k x i, (φ ⟨k,x⟩ i).val = origin k (finSumFinEquiv i)+(x i).val)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hη₁ : η < 1)
    (hwidth : ∀ k i, (L k : ℝ) ≤ δ*((origin k i : ℝ)+1))
    (ha : ∀ k i, (A k : ℝ)/d ≤
      slope (fun x => (height u O j x : ℝ)) (L k) (origin k) (Fin.castAdd q i)+η)
    (hb : ∀ k i, (B k : ℝ)/d ≤
      slope (fun x => (height u O j x : ℝ)) (L k) (origin k) (Fin.natAdd p i)+η) :
    cubeVolume φ A B d ≤ ((1+δ)/(1-η))*((↑(p+q) : ℝ)*(size O j : ℝ)) := by
  let ix : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let g (x : Point (Fin (p+q))) : ℝ := height u O j x
  let proj (x : Grid p q n) : Point (Fin (p+q)) := fun i => (x (ix.symm i)).val
  let v (k : J) (i : Fin p ⊕ Fin q) := slope g (L k) (origin k) (ix i)
  let drop (k : Lattice p q L) (i : Fin p ⊕ Fin q) :=
    g (proj (φ k))-g (step (proj (φ k)) (ix i))
  let low (k : J) (i : Fin p ⊕ Fin q) : ℝ := (origin k (ix i) : ℝ)+1
  have hg : Antitone g := Staircase.cast_height_antitone u hO j
  have hAvg (k : J) (i : Fin p ⊕ Fin q) :
      (Fintype.card (Fin p ⊕ Fin q → Fin (L k)) : ℝ)*v k i = ∑ x, drop ⟨k,x⟩ i := by
    let ψ := Equiv.arrowCongr ix (Equiv.refl (Fin (L k)))
    have hcoord (x : Fin p ⊕ Fin q → Fin (L k)) :
        proj (φ ⟨k,x⟩) = fun l => origin k l+((ψ x) l).val := by
      funext l
      refine (hlattice k x (ix.symm l)).trans ?_
      rw [show finSumFinEquiv (ix.symm l) = l from ix.apply_symm_apply l]
      rfl
    have hsum :
        (∑ x, drop ⟨k,x⟩ i) = ∑ z : Digit (Fin (p+q)) (L k),
          (g (fun l => origin k l+(z l).val) -
            g (step (fun l => origin k l+(z l).val) (ix i))) := by
      apply Fintype.sum_equiv ψ
      intro x
      simp only [drop,hcoord x]
    have hcard : Fintype.card (Fin p ⊕ Fin q → Fin (L k)) =
        Fintype.card (Digit (Fin (p+q)) (L k)) := Fintype.card_congr ψ
    let _ : Nonempty (Digit (Fin (p+q)) (L k)) := ⟨fun _ => ⟨0,hL k⟩⟩
    rw [hsum,hcard]
    unfold v slope cubeAvg avg
    have hp : 0 < Fintype.card (Digit (Fin (p+q)) (L k)) := Fintype.card_pos
    have hn : (Fintype.card (Digit (Fin (p+q)) (L k)) : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [Fintype.card_fun,Fintype.card_fin] at hn ⊢
    rw [mul_div_cancel₀ _ hn]
    apply Finset.sum_congr
    · ext z
      simp
    · intro z _
      rfl
  have hw (k : Lattice p q L) (i : Fin p ⊕ Fin q) :
      low k.1 i ≤ (φ k i).val+1 ∧ (φ k i).val+1 ≤ (1+δ)*low k.1 i := by
    rcases k with ⟨k,x⟩
    dsimp [low,ix]
    rw [hlattice]
    push_cast
    have hx : ((x i).val : ℝ) ≤ L k := by exact_mod_cast (x i).isLt.le
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (x i).val],by nlinarith only [hx,hwidth k (finSumFinEquiv i)]⟩
  have hleft := cubeVolume_absorbed φ A B d hd hmin v low drop hδ hη hη₁ ha hb
    (fun _ _ => slope_nonneg g hg _ _ _) (fun _ _ => sub_nonneg.mpr (hg (le_step _ _))) hAvg hw
  exact hleft.trans (mul_le_mul_of_nonneg_left (staircase_cube_drops u O hO j φ) (by positivity))


end Volume
end HilbertQuarter.Mesh
