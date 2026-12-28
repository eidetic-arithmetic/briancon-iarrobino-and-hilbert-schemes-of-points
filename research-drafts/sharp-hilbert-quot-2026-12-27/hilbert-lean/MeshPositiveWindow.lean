import MeshPositiveWeights

/-!
# A centered weight window for positive pieces

The common denominator multiplies the real strip width. Rounding errors
depend only on differences of coordinates inside the cell, since the
vertical coefficient is exact and the center cancels.
-/

noncomputable section
open scoped BigOperators
namespace HilbertQuarter.Mesh
open Box Sample Branch Staircase

variable {U : Type} [Fintype U] {m e n : ℕ}
  {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]
  (u : U ≃ Fin (m+1))

private theorem dot_integral (d : ℕ) (fit : Fin m → R) (b : Idx U e n) :
    (dot (integralWeights u d fit) (fun l => (b.2 l).val) : R) =
      (∑ i, (oddNumerator d (max 1 (fit i)) : R) * (base u b i : R)) + (d : R) * (last u b : R) := by
  unfold dot
  rw [Fintype.sum_equiv u _ (fun i => integralWeights u d fit (u.symm i) * (b.2 (u.symm i)).val)
    (fun i => by simp), Fin.sum_univ_castSucc]
  simp [base, last, Nat.cast_sum]

/-- Rounding widens the weight diameter by at most one cell width times
the sum of the horizontal coefficient errors. -/
theorem integralWeight_window (d L : ℕ) (fit : Fin m → R) {η err c : R}
    (hη : 0 ≤ η) (hfit : ∀ i, 1 - η ≤ fit i) {x y : Idx U e n}
    (hx : |affineValue (chartWeights u fit) x - c| ≤ err)
    (hy : |affineValue (chartWeights u fit) y - c| ≤ err)
    (hbase : ∀ i, |(base u x i : R) - (base u y i : R)| ≤ L) :
    |(dot (integralWeights u d fit) (fun l => (x.2 l).val) : R) -
      (dot (integralWeights u d fit) (fun l => (y.2 l).val) : R)| ≤
      2 * (d : R) * err + (m : R) * ((1 + (d : R) * η) * L) := by
  let a (i : Fin m) : R := (oddNumerator d (max 1 (fit i)) : R) - (d : R) * fit i
  let p (i : Fin m) : R := (base u x i : R) - (base u y i : R)
  have ha (i : Fin m) : |a i| ≤ 1 + (d : R) * η := by
    simpa [a] using integralWeights_error u d fit hη hfit (u.symm i.castSucc)
  have he :
    (dot (integralWeights u d fit) (fun l => (x.2 l).val) : R) -
      (dot (integralWeights u d fit) (fun l => (y.2 l).val) : R) =
        (d : R) * (affineValue (chartWeights u fit) x - affineValue (chartWeights u fit) y) +
          ∑ i, a i * p i := by
    rw [dot_integral, dot_integral, affineValue_chartWeights, affineValue_chartWeights]
    simp only [a, p, sub_mul, mul_sub, mul_add, Finset.sum_sub_distrib]
    have hs (b : Idx U e n) : (d : R) * (∑ i, (base u b i : R) * fit i) =
        ∑ i, (d : R) * fit i * (base u b i : R) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs x, hs y]
    ring
  rw [he]
  have hΔ : |affineValue (chartWeights u fit) x - affineValue (chartWeights u fit) y| ≤ 2 * err := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, (abs_le.mp hy).1, (abs_le.mp hy).2]
  have hfirst : |(d : R) * (affineValue (chartWeights u fit) x -
      affineValue (chartWeights u fit) y)| ≤ 2 * (d : R) * err := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    calc
      _ ≤ (d : R) * (2 * err) := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
      _ = _ := by ring
  have hsecond : |∑ i, a i * p i| ≤ (m : R) * ((1 + (d : R) * η) * L) := by
    calc
      _ ≤ ∑ i, |a i * p i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (1 + (d : R) * η) * L := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (ha i) (hbase i) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

/-- The expanded capacity is the core capacity times an explicit relative
factor that tends to one with the successor extension divided by the side. -/
theorem positiveCopies_relative {m L E d : ℕ}
    (hm : 0 < m) (hL : 0 < L) (hd : 0 < d) (hdiv : d ∣ L) :
    (positiveCopies m L E d : R) ≤
      (1 + ((E : R) + d) / L) ^ m * (positiveCore m L d : R) := by
  have hL' : (0 : R) < L := by exact_mod_cast hL
  have hd' : (0 : R) < d := by exact_mod_cast hd
  have hcore : (d : R) * (positiveCore m L d : R) = (L : R) ^ m := by
    exact_mod_cast positiveCore_mul hm hdiv
  have hcopy : (d : R) * (positiveCopies m L E d : R) ≤ ((L : R) + E + d) ^ m := by
    exact_mod_cast (positiveCopies_mul (m := m) (L := L) (E := E) (d := d) hm)
  apply (mul_le_mul_iff_right₀ hd').mp
  calc
    _ ≤ ((L : R) + E + d) ^ m := hcopy
    _ = _ := by
      rw [mul_left_comm, hcore, ← mul_pow]
      congr 1
      rw [add_mul, one_mul, div_mul_cancel₀ _ hL'.ne']
      ring

variable {J B : Type} [Fintype B] [DecidableEq J]

/-- One more than the greatest term weight in the piece. -/
def pieceHeight (a : B → Term J U) (l : J) (w : U → ℕ) : ℕ :=
  ((Finset.univ : Finset B).filter (fun b => (a b).1 = l)).sup (fun b => dot w (a b).2) + 1

theorem pieceHeight_bounds {a : B → Term J U} {l : J} {w : U → ℕ} {G : ℕ}
    (hgap : ∀ b c, (a b).1 = l → (a c).1 = l → dot w (a b).2 ≤ dot w (a c).2 + G)
    {b : B} (hb : (a b).1 = l) :
    dot w (a b).2 < pieceHeight a l w ∧ pieceHeight a l w ≤ dot w (a b).2 + G + 1 := by
  unfold pieceHeight
  refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun b => dot w (a b).2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)), ?_⟩
  apply Nat.add_le_add_right
  exact Finset.sup_le_iff.mpr fun c hc => hgap c b (Finset.mem_filter.mp hc).2 hb

/-- Positive pieces meet the sampled interpolation capacity using the
integer strip diameter as their successor budget. -/
theorem positive_piece (b : B → Idx U e n) (owner : B → J) (l : J)
    (origin : U → ℕ) (s L E : ℕ) (k : Fin m) (fit : Fin m → R) {η err c : R}
    (hη : 0 ≤ η) (hfit : ∀ i, 1 - η ≤ fit i)
    (hstrip : ∀ x, owner x = l → |affineValue (chartWeights u fit) (b x) - c| ≤ err)
    (hbox : ∀ x, owner x = l → ∀ i, i ≠ u.symm (Fin.last m) →
      origin i ≤ ((b x).2 i).val ∧ ((b x).2 i).val < origin i + L)
    (hbudget : let d : ℕ := 2 ^ (s+1)
      2 * (d : R) * err + (m : R) * ((1 + (d : R) * η) * L) ≤ (d : R) * E) :
    let d : ℕ := 2 ^ (s+1)
    let w := integralWeights u d fit
    let a : B → Term J U := fun x => (owner x, fun i => ((b x).2 i).val)
    let H := pieceHeight a l w
    (∀ x, owner x = l → dot w (a x).2 < H) ∧
      (∀ t < H, ∀ S : Finset (U → ℕ),
        (∀ y ∈ S, Hits a l y ∧ dot w y = t) → S.card ≤ positiveCopies m L E d) := by
  classical
  dsimp only
  let d : ℕ := 2 ^ (s+1)
  let w := integralWeights u d fit
  let a : B → Term J U := fun x => (owner x, fun i => ((b x).2 i).val)
  let j := u.symm (Fin.last m)
  have hd : 0 < d := by positivity
  have heven : Even d := by
    refine ⟨2 ^ s, ?_⟩
    simp [d, pow_succ', two_mul]
  have hwj : w j = d := integralWeights_last u d fit
  have hne (i : Fin m) : j ≠ u.symm i.castSucc :=
    u.symm.injective.ne (Fin.castSucc_ne_last i).symm
  have hw (i : U) (hi : i ≠ j) : d ≤ w i := by
    have haux (t : Fin (m+1)) : t ≠ Fin.last m → d ≤ w (u.symm t) :=
      Fin.lastCases (motive := fun t => t ≠ Fin.last m → d ≤ w (u.symm t))
        (fun h => (h rfl).elim) (fun i _ => by
        dsimp only [w]
        rw [integralWeights_base]
        exact (oddNumerator_gt heven (le_max_left _ _)).le) t
    have hh : u i ≠ Fin.last m := fun h => hi (u.eq_symm_apply.mpr h)
    simpa only [u.symm_apply_apply] using haux (u i) hh
  have hwk : Nat.Coprime d (w (u.symm k.castSucc)) := by
    change Nat.Coprime d (integralWeights u d fit (u.symm k.castSucc))
    rw [integralWeights_base]
    exact coprime_odd_numerator _ _ (oddNumerator_odd _ _)
  have hgap (x y : B) (hx : (a x).1 = l) (hy : (a y).1 = l) :
      dot w (a x).2 ≤ dot w (a y).2 + d * E := by
    have hb (i : Fin m) : |(base u (b x) i : R) - (base u (b y) i : R)| ≤ L := by
      obtain ⟨hx₀, hx₁⟩ := hbox x hx (u.symm i.castSucc) (hne i).symm
      obtain ⟨hy₀, hy₁⟩ := hbox y hy (u.symm i.castSucc) (hne i).symm
      have h₁ : base u (b x) i ≤ base u (b y) i + L := by dsimp [base]; omega
      have h₂ : base u (b y) i ≤ base u (b x) i + L := by dsimp [base]; omega
      have h₁' : (base u (b x) i : R) ≤ base u (b y) i + (L : R) := by exact_mod_cast h₁
      have h₂' : (base u (b y) i : R) ≤ base u (b x) i + (L : R) := by exact_mod_cast h₂
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hwin := integralWeight_window u d L fit hη hfit (hstrip x hx) (hstrip y hy) hb
    have hcast : (dot w (a x).2 : R) ≤ (dot w (a y).2 : R) + (d : R) * E := by
      have h := (abs_le.mp hwin).2.trans hbudget
      change (dot w (a x).2 : R) - (dot w (a y).2 : R) ≤ (d : R) * E at h
      linarith
    exact_mod_cast hcast
  refine ⟨fun x hx => (pieceHeight_bounds hgap hx).1, ?_⟩
  intro t ht S hS
  have hcard : Fintype.card U = m+1 := by simpa using Fintype.card_congr u
  rw [← card_off_axis (j := j) hcard]
  exact positive_capacity a l w origin (hne k) hd hwj hwk hw le_rfl
    (fun x hx => ⟨(pieceHeight_bounds hgap hx).2, hbox x hx⟩) ht S hS

end HilbertQuarter.Mesh
