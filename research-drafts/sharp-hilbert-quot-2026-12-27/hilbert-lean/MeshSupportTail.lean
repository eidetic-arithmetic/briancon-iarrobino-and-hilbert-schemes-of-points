import MeshSupportConcentration

/-! # Count retained by a distinguished local chart -/

noncomputable section
open scoped Classical BigOperators Cardinal
namespace HilbertQuarter.MeshSupport
open Module ChartPoints MatrixChart Monomial Jets ChartRing Parameters
attribute [local instance] varType

theorem tail_support_cost {I : Type} [Fintype I] [DecidableEq I] (p : I)
    (v : I → ℕ) (y : I → ℝ) {α A C : ℝ} (hα : 1 ≤ α) (hA : 0 ≤ A)
    (hlocal : ∀ i, y i ≤ A * (v i : ℝ) ^ α + C * (v i : ℝ)) :
    let R := ∑ q ∈ Finset.univ.erase p, v q
    (∑ q ∈ Finset.univ.erase p, y q) ≤ A * (R : ℝ) ^ α + C * (R : ℝ) := by
  let S := (Finset.univ : Finset I).erase p
  let N := ∑ q ∈ S, v q
  have hsize (q : S) : (v q : ℝ) ≤ N := by
    exact_mod_cast (Finset.single_le_sum (fun (i : I) _ => Nat.zero_le (v i)) q.property)
  have hvol : (∑ q : S, v q) = N := Finset.sum_coe_sort _ _
  have hsum := sum_support_cost (fun q : S => v q) (fun q => y q) hα hA hvol hsize (fun q => hlocal q)
  rw [Finset.sum_coe_sort] at hsum
  change _ ≤ A * (N : ℝ) ^ α + C * (N : ℝ)
  have he : (N : ℝ) * (N : ℝ) ^ (α - 1) = (N : ℝ) ^ α := by
    by_cases hn : N = 0
    · simp [hn, Real.zero_rpow (by linarith : α ≠ 0)]
    · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
      calc
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (α - 1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN, show 1 + (α - 1) = α by ring]
  rwa [mul_assoc A, he] at hsum

variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed F]
  {m e n : ℕ} {L : Frame m e} [Finite (Col L)] {x : Cell L → F}

/-- The normalized punctual chart at a specified support retains the
global count up to moving support and the cost of the residual length. -/
theorem chart_count_at_support_equiv (hL : Valid L n)
    (hx : Normal L n false (ops L x) (generators L x)) (p : Point (ops L x))
    (D : ℕ → ℕ) (hpunct : ∀ v, topologicalKrullDim (QuotScheme.scheme K true m e v) ≤ ↑(D v))
    {α A C : ℝ} (hα : 1 ≤ α) (hA : 0 ≤ A)
    (hlocal : ∀ v : ℕ, (D v : ℝ) ≤ A * (v : ℝ) ^ α + C * (v : ℝ)) :
    let v := finrank F (block (ops L x) p)
    ∃ (Q : Frame m e) (hQ : Valid Q v),
      let _ := colType Q hQ
      ∃ (y : Cell Q → F) (g : block (ops L x) p ≃ₗ[F] Space Q F),
        Normal Q v true (ops Q y) (generators Q y) ∧
        (∀ i a, g (restrictBlock (ops L x) hx.1 p i a) = ops Q y i (g a) + p.val i • g a) ∧
        (∀ k, g (projected (ops L x) (generators L x) hx.1 p k) = generators Q y k) ∧
        ((count K x).toNat : ℝ) ≤ ((count K y).toNat : ℝ) + ((m+1) * n : ℕ) +
          A * ((n - v : ℕ) : ℝ) ^ α + C * ((n - v : ℕ) : ℝ) := by
  let T := ops L x
  let : Fintype (Point T) := pointType T hx.1
  let v (q : Point T) := finrank F (block T q)
  let S := (Finset.univ : Finset (Point T)).erase p
  have hdim : finrank F (Space L F) = n := by
    let _ := colType L hL
    exact (finrank_pi (R := F) (ι := Col L)).trans (col_card L hL)
  obtain ⟨Q,hQ,y,hyn,hg,hvol,hcost⟩ := chart_support_overhead_equiv (K := K) hL hx
  have hvn : Fintype.card (Point T) ≤ n := (points_card_le T hx.1).trans_eq hdim
  have hy (q : Point T) : count K (y q) ≤ ↑(D (v q)) := by
    let _ := colType (Q q) (hQ q)
    exact (QuotScheme.upper_iff K true m e (v q) (D (v q))).1 (hpunct (v q))
      (Q q) (hQ q) F (y q) (hyn q)
  have hrem : (∑ q ∈ S, v q) = n - v p := by
    have he := Finset.sum_erase_add (Finset.univ : Finset (Point T)) v (Finset.mem_univ p)
    change (∑ q ∈ S, v q) + v p = ∑ q, v q at he
    rw [show (∑ q, v q) = n from hvol] at he
    omega
  have htail := tail_support_cost p v (fun q => (D (v q) : ℝ)) hα hA (fun q => hlocal (v q))
  change (∑ q ∈ S, (D (v q) : ℝ)) ≤ A * ((∑ q ∈ S, v q : ℕ) : ℝ) ^ α +
    C * ((∑ q ∈ S, v q : ℕ) : ℝ) at htail
  rw [hrem] at htail
  let _ := colType (Q p) (hQ p)
  let d := (count K (y p)).toNat
  have hd : (d : Cardinal) = count K (y p) :=
    Cardinal.cast_toNat_of_lt_aleph0 (Parameters.finite K (y p))
  have hcharged : count K x ≤ ↑((m+1) * n + (∑ q ∈ S, D (v q)) + d) := by
    have hm : ((m+1) * Fintype.card (Point T) : ℕ) ≤ (m+1)*n := Nat.mul_le_mul_left _ hvn
    calc
      _ ≤ ↑((m+1) * Fintype.card (Point T)) + (∑ q ∈ S, count K (y q)) + count K (y p) := by
        simpa [S, Finset.sum_erase_add, add_assoc] using hcost
      _ ≤ _ := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, hd]
        exact add_le_add (add_le_add (by exact_mod_cast hm) (Finset.sum_le_sum fun q _ => hy q)) le_rfl
  have hNat : (count K x).toNat ≤ (m+1)*n + (∑ q ∈ S, D (v q)) + d := by
    simpa only [Cardinal.toNat_natCast] using Cardinal.toNat_le_toNat hcharged Cardinal.natCast_lt_aleph0
  have hReal : ((count K x).toNat : ℝ) ≤ ((m+1)*n : ℕ) + (∑ q ∈ S, (D (v q) : ℝ)) + (d : ℝ) := by
    exact_mod_cast hNat
  obtain ⟨g,hops,hgen⟩ := hg p
  exact ⟨Q p,hQ p,y p,g,hyn p,hops,hgen,by change _ ≤ (d : ℝ) + _ + _ + _; linarith⟩

theorem chart_count_at_support (hL : Valid L n)
    (hx : Normal L n false (ops L x) (generators L x)) (p : Point (ops L x))
    (D : ℕ → ℕ) (hpunct : ∀ v, topologicalKrullDim (QuotScheme.scheme K true m e v) ≤ ↑(D v))
    {α A C : ℝ} (hα : 1 ≤ α) (hA : 0 ≤ A)
    (hlocal : ∀ v : ℕ, (D v : ℝ) ≤ A * (v : ℝ) ^ α + C * (v : ℝ)) :
    let v := finrank F (block (ops L x) p)
    ∃ (Q : Frame m e) (hQ : Valid Q v),
      let _ := colType Q hQ
      ∃ y : Cell Q → F,
        Normal Q v true (ops Q y) (generators Q y) ∧
        ((count K x).toNat : ℝ) ≤ ((count K y).toNat : ℝ) + ((m+1) * n : ℕ) +
          A * ((n - v : ℕ) : ℝ) ^ α + C * ((n - v : ℕ) : ℝ) := by
  obtain ⟨Q,hQ,y,_,hy,_,_,hc⟩ := chart_count_at_support_equiv hL hx p D hpunct hα hA hlocal
  exact ⟨Q,hQ,y,hy,hc⟩

end HilbertQuarter.MeshSupport
