import MeshVolume
import MeshPositiveWindow
import MeshRigidity

/-!
# The joint bill for positive parent cubes

The full base cubes pay for the exact common-denominator core. Remaining
copies account for the successor extension, and the conductor fees
are charged once per copy.
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Branch MeshCharge MeshOptimize MeshAssignment
open scoped Classical BigOperators

variable {J : Type} [Fintype J] [DecidableEq J]

def cubeVolume {p q N : ℕ} {L : J → ℕ} (φ : Lattice p q L ↪ Grid p q N)
    (A B : J → ℕ) (d : ℕ) : ℝ :=
  ∑ k : Lattice p q L, (X (φ k)*A k.1 + Y (φ k)*B k.1)/(d : ℝ)

omit [DecidableEq J] in
theorem cubeVolume_eq {p q N : ℕ} {L : J → ℕ} (φ : Lattice p q L ↪ Grid p q N)
    (A B : J → ℕ) (a b : Grid p q N → ℕ) (d : ℕ)
    (h : ∀ j x, a (φ ⟨j,x⟩) = A j ∧ b (φ ⟨j,x⟩) = B j) :
    volume (univ.map φ) a b d = cubeVolume φ A B d := by
  rw [volume,sum_map]
  unfold cubeVolume
  rw [div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl (fun k _ => by rw [(h k.1 k.2).1,(h k.1 k.2).2,div_eq_mul_inv])

omit [DecidableEq J] in
/-- If every rounded numerator is close to a mean drop on its parent,
the weighted volume is bounded by the weighted actual drops, the
coordinate weight variation within a parent, and the rounding error. -/
theorem cubeVolume_le {p q N : ℕ} {L : J → ℕ} (φ : Lattice p q L ↪ Grid p q N)
    (A B : J → ℕ) (d : ℕ) (v low : J → (Fin p ⊕ Fin q) → ℝ)
    (drop : Lattice p q L → (Fin p ⊕ Fin q) → ℝ)
    {δ η : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ j i, (A j : ℝ)/d ≤ v j (.inl i)+η)
    (hb : ∀ j i, (B j : ℝ)/d ≤ v j (.inr i)+η)
    (hv : ∀ j i, 0 ≤ v j i) (hd : ∀ k i, 0 ≤ drop k i)
    (havg : ∀ j i,
      (Fintype.card (Fin p ⊕ Fin q → Fin (L j)) : ℝ)*v j i = ∑ x, drop ⟨j,x⟩ i)
    (hw : ∀ k i, low k.1 i ≤ (φ k i).val+1 ∧ (φ k i).val+1 ≤ (1+δ)*low k.1 i) :
    cubeVolume φ A B d ≤
      (1+δ) * (∑ k : Lattice p q L, ∑ i, ((φ k i).val+1 : ℝ)*drop k i) +
        η*(∑ k : Lattice p q L, ∑ i, ((φ k i).val+1 : ℝ)) := by
  let w (k : Lattice p q L) (i : Fin p ⊕ Fin q) : ℝ := (φ k i).val+1
  have hpart (j : J) (i : Fin p ⊕ Fin q) :
      ∑ x, w ⟨j,x⟩ i * v j i ≤ (1+δ)*∑ x, w ⟨j,x⟩ i * drop ⟨j,x⟩ i :=
    weighted_average_rectangle univ (fun x => w ⟨j,x⟩ i) (fun x => drop ⟨j,x⟩ i)
      (v j i) (low j i) δ hδ (fun _ _ => hd _ _) (fun _ _ => hw _ _)
      (by simpa only [card_univ] using havg j i) (hv j i)
  have ht : (∑ k : Lattice p q L, ∑ i, w k i*v k.1 i) ≤
      (1+δ)*(∑ k : Lattice p q L, ∑ i, w k i*drop k i) := by
    simp only [Fintype.sum_sigma]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    conv => lhs; rw [sum_comm]
    conv => rhs; rw [sum_comm,Finset.mul_sum]
    exact sum_le_sum (fun i _ => hpart j i)
  unfold cubeVolume
  calc
    _ ≤ ∑ k : Lattice p q L, ∑ i, w k i*(v k.1 i+η) :=
      sum_le_sum (fun k _ => point_charge (φ k) (A k.1) (B k.1) d (v k.1) (ha k.1) (hb k.1))
    _ = (∑ k : Lattice p q L, ∑ i, w k i*v k.1 i) +
        η*(∑ k : Lattice p q L, ∑ i, w k i) := by
      simp_rw [mul_add,sum_add_distrib,Finset.mul_sum,mul_comm η]
    _ ≤ _ := add_le_add ht (le_refl _)

abbrev PositiveCopies (m : ℕ) (L E : J → ℕ) (d : ℕ) :=
  Σ j, Fin (positiveCopies m (L j) (E j) d)

private def coreEmbedding (m : ℕ) (L E : J → ℕ) (d : ℕ) :
    Core m L d ↪ PositiveCopies m L E d where
  toFun i := ⟨i.1,Fin.castLE (positiveCore_le m (L i.1) (E i.1) d) i.2⟩
  inj' := by
    rintro ⟨j,i⟩ ⟨k,l⟩ h
    have hj : j = k := congrArg Sigma.fst h
    subst k
    have hval := congrArg (fun a : PositiveCopies m L E d => a.2.val) h
    exact congrArg (Sigma.mk j) (Fin.ext hval)

private def coreEquiv (m : ℕ) (L E : J → ℕ) (d : ℕ) :
    Core m L d ≃ ↥(univ.map (coreEmbedding m L E d)) :=
  Equiv.ofBijective (fun x => ⟨coreEmbedding m L E d x,mem_map.mpr ⟨x,mem_univ _,rfl⟩⟩) <|
    ⟨fun _ _ h => (coreEmbedding m L E d).injective (congrArg Subtype.val h),fun x => by
      obtain ⟨a,_,ha⟩ := mem_map.mp x.property
      exact ⟨a,Subtype.ext ha⟩⟩

/-- The uniform single-copy conductor fee at bounded numerator. -/
def positiveFee (d T : ℕ) : ℕ := (T*d)^2 + T^2

private theorem fee_le {σ : Slope} {d T : ℕ} (hd : σ.d = d) (hT : σ.a ≤ T) :
    σ.fee ≤ positiveFee d T := by
  unfold Slope.fee Branch.error positiveFee
  rw [hd]
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hT) _) (Nat.pow_le_pow_left hT _)

private theorem common_sqMass {I : Type} [Fintype I] [DecidableEq I] (S : Finset I)
    (σ : I → Slope) (side : I → Bool) (d T : ℕ)
    (hd : ∀ i ∈ S, (σ i).d = d) (hT : ∀ i ∈ S, (σ i).a ≤ T) :
    sqMass σ side S ≤ d*T*S.card^2+2*positiveFee d T*S.card := by
  unfold sqMass
  calc
    _ ≤ ∑ _i ∈ S, (2*positiveFee d T + ∑ _j ∈ S, d*T) := by
      apply sum_le_sum
      intro i hi
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (fee_le (hd i hi) (hT i hi))) ?_
      apply sum_le_sum
      intro j hj
      by_cases hs : side i = side j
      · rw [ite_eq_left hs, Slope.hit,hd i hi]
        exact (min_le_right _ _).trans (Nat.mul_le_mul_left _ (hT j hj))
      · simp [hs]
    _ = _ := by simp [sum_const,Nat.mul_add,pow_two]; ring

omit [DecidableEq J] in
/-- A relative successor extension controls the number of extra
copies uniformly over the parent family. -/
theorem positiveCopies_surplus {m : ℕ} {L E : J → ℕ} {d : ℕ} {κ : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hL : ∀ j, 0 < L j) (hdiv : ∀ j, d ∣ L j)
    (hE : ∀ j, ((E j : ℝ)+d)/L j ≤ κ) :
    (Fintype.card (PositiveCopies m L E d) : ℝ) ≤
      (1+κ)^m*(Fintype.card (Core m L d) : ℝ) := by
  simp only [PositiveCopies,Core,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j _
  refine (positiveCopies_relative (R := ℝ) hm (hL j) hd (hdiv j)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith [hE j]) _) (Nat.cast_nonneg _)

/-- One assignment for all positive-plane copies. The sharp core pays
the squared simplex benchmark and the indicated linear rounding and
fee costs. The surplus is paid in the joint norm. -/
theorem positive_budget {p q N d T : ℕ} {L E : J → ℕ}
    (φ : Lattice p (q+1) L ↪ Grid p (q+1) N) (a b : J → Slope)
    (hp : q+1 ≤ p) (hq : p ≤ q+2) (hd : 0 < d) (hTd : d ≤ T)
    (hdiv : ∀ j, d ∣ L j) (hden : ∀ j, (a j).d = d ∧ (b j).d = d)
    (hmin : ∀ j, d ≤ (a j).a ∧ d ≤ (b j).a)
    (hmax : ∀ j, (a j).a ≤ T ∧ (b j).a ≤ T)
    {ρ R : ℝ} (hR : 0 < R)
    (hcopies : (Fintype.card (PositiveCopies (p+(q+1)) L E d) : ℝ) ≤
      (1+ρ)*(Fintype.card (Core (p+(q+1)) L d) : ℝ))
    (hvolume : cubeVolume φ (fun j => (a j).a) (fun j => (b j).a) d ≤
      (↑(p+(q+1)) : ℝ) * (R^(p+(q+1)+1)/(↑(p+(q+1)+1).factorial : ℝ))) :
    ∃ side : PositiveCopies (p+(q+1)) L E d → Bool,
      let σ (i : PositiveCopies (p+(q+1)) L E d) := if side i then a i.1 else b i.1
      let C := (Fintype.card (Core (p+(q+1)) L d) : ℝ)
      let H := simplexArea (p+(q+1)) R
      let F := (positiveFee d T : ℝ)
      let spill := Real.sqrt ((d : ℝ)*T*(ρ*C)^2 + 2*F*(ρ*C))
      (d : ℝ)*C ≤ H ∧
      mass σ side univ ≤ Real.sqrt (2*(H^2/4 + ((d : ℝ)*T+F)*C)) + spill ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → (d : ℝ)*C ≤ (1-ε)*H →
          (d : ℝ)*T*C ≤ (ε^2/(4*(↑(p+(q+1)+1) : ℝ)))*H^2/4 →
          mass σ side univ <
            Real.sqrt (2*((1-ε^2/(4*(↑(p+(q+1)+1) : ℝ)))^2*H^2/4 + F*C)) + spill := by
  let m := p+(q+1)
  let r := m+1
  let D := univ.map φ
  let I := Core m L d
  let V := PositiveCopies m L E d
  let C : ℝ := Fintype.card I
  let H := simplexArea m R
  let F : ℝ := positiveFee d T
  let spill := Real.sqrt ((d : ℝ)*T*(ρ*C)^2+2*F*(ρ*C))
  let A (i : I) := (a i.1).a
  let B (i : I) := (b i.1).a
  obtain ⟨a',b',hab,hmatch⟩ := sum_cube_charge φ (fun j => (a j).a) (fun j => (b j).a)
    hdiv (by omega)
  have hvol : volume D a' b' d ≤ (m : ℝ)*(R^r/(r.factorial : ℝ)) :=
    (cubeVolume_eq φ _ _ a' b' d hab).le.trans hvolume
  obtain ⟨core,hcore,hnear⟩ := MeshOptimize.assignment D a' b' (univ : Finset I) A B hp hq hd hTd
    (fun i _ => (hmin i.1).1) (fun i _ => (hmin i.1).2) hmatch hR hvol
  let K : Finset V := univ.map (coreEmbedding m L E d)
  let coreEq : I ≃ K := coreEquiv m L E d
  let extra : Finset V := univ \ K
  let side (i : V) : Bool := if hk : i ∈ K then core (coreEq.symm ⟨i,hk⟩) else false
  let σ (i : V) : Slope := if side i then a i.1 else b i.1
  let σc (i : I) : Slope := if core i then a i.1 else b i.1
  have hside (i : I) : side (coreEq i).val = core i := by
    dsimp only [side]
    rw [dite_eq_left (coreEq i).property,
      show (⟨(coreEq i).val,(coreEq i).property⟩ : K) = coreEq i from Subtype.ext rfl,
      Equiv.symm_apply_apply]
  have hσ (i : I) : σ (coreEq i).val = σc i := by
    unfold σ σc
    rw [hside]
    rfl
  have hcoreMass := Mesh.mass_reindex σ side K coreEq σc core hσ hside
  let En : ℝ := (d : ℝ)*value T (univ : Finset I) A B core
  let Err := rounding (univ : Finset I) A B T d
  let Fees : ℝ := ∑ i : I, (σc i).fee
  change En/2 ≤ H^2/4 + Err at hcore
  change ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
    (1-ε^2/(2*(r : ℝ)))*Real.sqrt (En/2)*H + Err ≤ En →
    (1-ε)*2*En ≤ (D.card : ℝ)^2 at hnear
  have hσDen (i : I) : (σc i).d = d := by
    unfold σc
    split
    · exact (hden i.1).1
    · exact (hden i.1).2
  have hσNum (i : I) : (σc i).a = if core i then A i else B i := by
    unfold σc A B
    split <;> rfl
  have hFee : Fees ≤ F*C := by
    unfold Fees
    calc
      _ ≤ ∑ _i : I, F := by
        apply sum_le_sum
        intro i _
        have hbnd : (σc i).a ≤ T := by
          unfold σc
          split
          · exact (hmax i.1).1
          · exact (hmax i.1).2
        dsimp only [F]
        exact_mod_cast fee_le (hσDen i) hbnd
      _ = F*C := by simp [C,mul_comm]
  have hRound : Err ≤ (d : ℝ)*T*C := by
    have ht (i : I) : min T (A i) + min T (B i) ≤ 2*T := by
      have h₁ := min_le_left T (A i)
      have h₂ := min_le_left T (B i)
      omega
    have hs : (∑ i : I, (min T (A i)+min T (B i) : ℕ)) ≤
        Fintype.card I*(2*T) := by
      exact (sum_le_sum (fun i _ => ht i)).trans_eq (by simp)
    have hr' : ((∑ i : I, (min T (A i)+min T (B i) : ℕ)) : ℝ) ≤ C*(2*(T : ℝ)) := by
      dsimp only [C]
      exact_mod_cast hs
    unfold Err rounding
    have hr'' := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) d)
    push_cast at hr'' ⊢
    nlinarith only [hr'']
  have hMass : (sqMass σc core (univ : Finset I) : ℝ) = En+2*Fees := by
    have hnat := branch_cost T d (univ : Finset I) A B core σc
      (fun i _ => hmax i.1) (fun i _ => ⟨hσDen i,hσNum i⟩)
    unfold En Fees
    exact_mod_cast hnat
  have hKcard : K.card = Fintype.card I :=
    (Fintype.card_coe K).symm.trans (Fintype.card_congr coreEq).symm
  have hsCard : (extra.card : ℝ) ≤ ρ*C := by
    have heq : extra.card + K.card = Fintype.card V := by
      simpa [extra] using card_sdiff_add_card_inter (univ : Finset V) K
    rw [hKcard] at heq
    have heqR : (extra.card : ℝ)+C = (Fintype.card V : ℝ) := by
      dsimp only [C]
      exact_mod_cast heq
    nlinarith only [heqR,hcopies]
  have hSpill : mass σ side extra ≤ spill := by
    have hnat := common_sqMass extra σ side d T
      (fun i _ => by unfold σ; split; exact (hden i.1).1; exact (hden i.1).2)
      (fun i _ => by unfold σ; split; exact (hmax i.1).1; exact (hmax i.1).2)
    have hcast : (sqMass σ side extra : ℝ) ≤
      (d : ℝ)*T*(extra.card : ℝ)^2 + 2*F*(extra.card : ℝ) := by
        dsimp only [F]
        exact_mod_cast hnat
    apply Real.sqrt_le_sqrt
    exact hcast.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsCard _) (by positivity))
      (mul_le_mul_of_nonneg_left hsCard (by positivity)))
  have htri : mass σ side univ ≤ mass σc core (univ : Finset I) + spill := by
    let isCore (i : V) : Bool := decide (i ∈ K)
    have ht := Mesh.triangle σ side univ isCore
    have htrue : (univ : Finset V).filter (fun i => isCore i = true) = K := by
      ext i
      simp [isCore]
    have hfalse : (univ : Finset V).filter (fun i => isCore i = false) = extra := by
      ext i
      simp [isCore,extra]
    rw [Fintype.sum_bool,htrue,hfalse,hcoreMass] at ht
    linarith only [ht,hSpill]
  have hDcard : (D.card : ℝ) = (d : ℝ)*C := by
    have he : D.card = d * Fintype.card I := by simpa [D,I] using hmatch (fun _ _ => 1)
    dsimp only [C]
    exact_mod_cast he
  have harea : (d : ℝ)*C ≤ H := by
    have hdeg := MeshRigidity.degree_le_volume D a' b' hd
      (fun i hi => by
        obtain ⟨x,_,rfl⟩ := mem_map.mp hi
        exact (hab x.1 x.2).1.symm ▸ (hmin x.1).1)
      (fun i hi => by
        obtain ⟨x,_,rfl⟩ := mem_map.mp hi
        exact (hab x.1 x.2).2.symm ▸ (hmin x.1).2)
    have hg := MeshRigidity.missing_charge D ∅ (gap := 0) hR.le (by simp)
    simp only [empty_sdiff,card_empty,Nat.cast_zero,zero_mul,add_zero,
      Fintype.card_sum,Fintype.card_fin] at hg
    apply le_of_mul_le_mul_left _ hR
    rw [← hDcard]
    have he : (m : ℝ)*(R^r/(r.factorial : ℝ)) + R^r/(r.factorial : ℝ) = R*H := by
      have hr : (r : ℝ) = (m : ℝ)+1 := by dsimp [r]; push_cast; rfl
      have hfac : (r.factorial : ℝ) = (r : ℝ)*(m.factorial : ℝ) := by
        change (↑(m+1).factorial : ℝ) = (↑(m+1) : ℝ)*(m.factorial : ℝ)
        rw [Nat.factorial_succ,Nat.cast_mul]
      rw [hfac,hr,show R^r = R^m*R from pow_succ _ _]
      unfold H simplexArea
      have hf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    linarith only [hg,hdeg,hvol,he]
  refine ⟨side,harea,?_ ,?_⟩
  · refine htri.trans (add_le_add ?_ (le_refl spill))
    change Real.sqrt (sqMass σc core univ : ℝ) ≤ Real.sqrt (2*(H^2/4 + ((d : ℝ)*T+F)*C))
    apply Real.sqrt_le_sqrt
    rw [hMass]
    linarith only [hcore,hRound,hFee]
  · intro ε hε hε₁ harea' hround'
    have hGap := MeshRigidity.energy_gap (r := r) (E := En) (H := H)
      (area := (D.card : ℝ)) (err := Err) (ε := ε)
      (by dsimp [r]; omega) (by positivity)
      (by unfold H simplexArea; positivity) (by positivity) hε hε₁
      (hDcard.symm ▸ harea') (hRound.trans hround')
      (fun h => hnear ε hε.le (by linarith) h)
    refine htri.trans_lt (add_lt_add_of_lt_of_le ?_ (le_refl spill))
    change Real.sqrt (sqMass σc core univ : ℝ) <
      Real.sqrt (2*((1-ε^2/(4*(r : ℝ)))^2*H^2/4 + F*C))
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [hMass]
    linarith only [hGap,hFee]

end HilbertQuarter.Mesh
