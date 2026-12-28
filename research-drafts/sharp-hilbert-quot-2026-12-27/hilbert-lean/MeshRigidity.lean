import MeshBranchCost
import MeshStaircase

/-!
# A finite gap from a missing low exponent

A height cap above the missing exponent pays for at most that many
occupied sites on each vertical line of a base rectangle. Right-endpoint
simplex charging converts the missing sites into an area deficit.
-/
noncomputable section
open scoped Classical BigOperators

namespace HilbertQuarter.MeshRigidity
open Finset

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The degree of the right endpoint of a base grid cell. -/
def degree {N : ℕ} (u : J → Fin N) : ℝ := ∑ j, (((u j).val : ℝ)+1)

/-- Right-endpoint rearrangement with an explicit contribution from a
set of missing points below the simplex face. -/
theorem missing_charge {N : ℕ} (D Q : Finset (J → Fin N)) {R gap : ℝ}
    (hR : 0 ≤ R) (hQ : ∀ u ∈ Q, degree u + gap ≤ R) :
    R * (D.card : ℝ) + gap * ((Q \ D).card : ℝ) ≤
      (∑ u ∈ D, degree u) + R^(Fintype.card J+1)/(↑(Fintype.card J+1).factorial : ℝ) := by
  let C := fun u : J → Fin N => max 0 (R-degree u)
  have hs := MeshGrid.simplex N (fun _ : J => 1) (fun _ => by norm_num) R
  simp only [Finset.prod_const,one_pow,mul_one,max_eq_right hR,one_mul] at hs
  have hsimplex : (∑ u, C u) ≤ R^(Fintype.card J+1)/(↑(Fintype.card J+1).factorial : ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [C,degree,mul_comm] using hs)
  have hmiss : gap * ((Q \ D).card : ℝ) ≤ ∑ u ∈ univ \ D, C u := by
    have hin : Q \ D ⊆ univ \ D := fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    calc
      _ = ∑ _u ∈ Q \ D, gap := by simp [mul_comm]
      _ ≤ ∑ u ∈ Q \ D, C u := by
        apply sum_le_sum
        intro u hu
        exact (by linarith only [hQ u (mem_sdiff.mp hu).1] : gap ≤ R-degree u).trans (le_max_right _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => le_max_left _ _)
  have hD : R*(D.card : ℝ) - ∑ u ∈ D, degree u ≤ ∑ u ∈ D, C u := by
    rw [show R*(D.card : ℝ) = ∑ _u ∈ D, R by simp [mul_comm],← Finset.sum_sub_distrib]
    exact sum_le_sum (fun _ _ => le_max_right _ _)
  have hsplit : (∑ u ∈ univ \ D, C u) + (∑ u ∈ D, C u) = ∑ u, C u :=
    sum_sdiff (subset_univ D)
  linarith only [hD,hmiss,hsplit,hsimplex]

private abbrev Transverse (i : J) (w : ℕ) := {j : J // j ≠ i} → Fin w

private def line (b : J → ℕ) (i : J) {w : ℕ} (v : Transverse i w) (t : ℕ) (j : J) : ℕ :=
  if hj : j = i then b j+t else b j+(v ⟨j,hj⟩).val

private def point (b : J → ℕ) (i : J) {w H N : ℕ}
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N)
    (v : Transverse i w × Fin (H+w)) : J → Fin N :=
  fun j => ⟨line b i v.1 v.2.val j,by
    have hj := fit j
    by_cases he : j = i
    · simp only [he,ite_true] at hj
      have hp := v.2.isLt
      simp only [line,he,dite_true]
      omega
    · simp only [he,ite_false] at hj
      have hp := (v.1 ⟨j,he⟩).isLt
      simp only [line,he,dite_false]
      omega⟩

omit [Fintype J] in
private theorem point_injective (b : J → ℕ) (i : J) {w H N : ℕ}
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N) :
    Function.Injective (point b i fit) := by
  intro v z hvz
  apply Prod.ext
  · funext j
    apply Fin.ext
    have he := congrArg Fin.val (congrFun hvz j.val)
    simpa [point,line,j.property] using he
  · apply Fin.ext
    have he := congrArg Fin.val (congrFun hvz i)
    simpa [point,line] using he

/-- The rectangle spans w steps transversely and H+w steps in
direction i. The starting lattice point is b. -/
def rectangle (b : J → ℕ) (i : J) (w H : ℕ) {N : ℕ}
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N) :
    Finset (J → Fin N) :=
  univ.image (point b i fit)

theorem mem_rectangle (b : J → ℕ) (i : J) (w H : ℕ) {N : ℕ}
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N) (x : J → Fin N) :
    x ∈ rectangle b i w H fit ↔
      ∀ j, b j ≤ (x j).val ∧ (x j).val < b j + (if j = i then H+w else w) := by
  constructor
  · rintro hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    intro j
    by_cases he : j = i
    · simp [point,line,he,v.2.isLt]
    · simp [point,line,he,(v.1 ⟨j,he⟩).isLt]
  · intro hx
    let v : Transverse i w := fun j => ⟨(x j.val).val-b j.val,by
      have hj := (hx j.val).2
      have hlow := (hx j.val).1
      rw [ite_eq_right j.property] at hj
      omega⟩
    let t : Fin (H+w) := ⟨(x i).val - b i,by have hh := (hx i).2; have hlow := (hx i).1; simp at hh; omega⟩
    refine mem_image.mpr ⟨(v,t),mem_univ _,?_⟩
    funext j
    apply Fin.ext
    by_cases h : j = i
    · subst j
      simp [point,line,t,Nat.add_sub_of_le (hx i).1]
    · simp [point,line,v,h,Nat.add_sub_of_le (hx j).1]

private theorem rectangle_card (b : J → ℕ) (i : J) (w H : ℕ) {N : ℕ}
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N) :
    (rectangle b i w H fit).card = w^(Fintype.card J-1)*(H+w) := by
  rw [rectangle,card_image_of_injective _ (point_injective b i fit),card_univ,Fintype.card_prod,
    Fintype.card_pi,Finset.prod_const,Fintype.card_fin,Fintype.card_fin]
  congr 2
  rw [card_univ,Fintype.card_subtype_compl,Fintype.card_subtype_eq]

private theorem rectangle_degree (b : J → ℕ) (i : J) (w H : ℕ) {N : ℕ}
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N)
    {u : J → Fin N} (hu : u ∈ rectangle b i w H fit) :
    degree u ≤ ((∑ j, b j) : ℕ) + H + (Fintype.card J : ℝ)*w := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hu
  have hpoint (j : J) : ((point b i fit v j).val + 1 : ℕ) ≤
      b j + (if j = i then H else 0) + w := by
    by_cases he : j = i
    · have hp := v.2.isLt
      simp only [point,line,he,dite_true,ite_true]
      omega
    · have hp := (v.1 ⟨j,he⟩).isLt
      simp only [point,line,he,dite_false,ite_false]
      omega
  unfold degree
  calc
    _ ≤ ∑ j, ((b j : ℝ) + (if j = i then (H : ℝ) else 0) + w) := by
      apply sum_le_sum
      intro j _
      exact_mod_cast hpoint j
    _ = _ := by simp [sum_add_distrib]

def drop (g : (J → ℕ) → ℝ) (i : J) {N : ℕ} (x : J → Fin N) : ℝ :=
  g (fun j => (x j).val) - g (Function.update (fun j => (x j).val) i ((x i).val+1))

omit [Fintype J] in
private theorem next_line (b : J → ℕ) (i : J) {w : ℕ} (v : Transverse i w) (t : ℕ) :
    Function.update (line b i v t) i (line b i v t i+1) = line b i v (t+1) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [line,Nat.add_assoc]
  · simp [line,he]

private theorem sum_drop (b : J → ℕ) (i : J) (w H : ℕ) {N : ℕ}
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N)
    (g : (J → ℕ) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hcap : ∀ x, b ≤ x → g x ≤ H) :
    ∑ u ∈ rectangle b i w H fit, drop g i u ≤ (w : ℝ)^(Fintype.card J-1)*(H : ℝ) := by
  rw [rectangle,sum_image (point_injective b i fit).injOn,Fintype.sum_prod_type]
  have hline (v : Transverse i w) :
      (∑ t : Fin (H+w), drop g i (point b i fit (v,t))) ≤ (H : ℝ) := by
    change (∑ t : Fin (H+w), (g (line b i v t.val) -
      g (Function.update (line b i v t.val) i (line b i v t.val i+1)))) ≤ _
    simp_rw [next_line]
    rw [Fin.sum_univ_eq_sum_range (fun t => g (line b i v t) - g (line b i v (t+1))) (H+w),
      Finset.sum_range_sub']
    apply (sub_le_iff_le_add).mpr
    apply (hcap _ _).trans (le_add_of_nonneg_right (hg _))
    intro j
    by_cases he : j = i <;> simp [line,he]
  refine (sum_le_sum (fun v _ => hline v)).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_pi,Finset.prod_const,
    Fintype.card_fin,Nat.cast_pow]
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

/-- Finite rigidity estimate. If the occupied part of the rectangle is
paid for by its actual directional drops, the height cap leaves at
least a cube of side w unpaid, up to the allowed charging error. -/
theorem rectangle_gap {N : ℕ} (D : Finset (J → Fin N))
    (b : J → ℕ) (i : J) (w H : ℕ)
    (fit : ∀ j, b j + (if j = i then H+w else w) ≤ N)
    (g : (J → ℕ) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hcap : ∀ x, b ≤ x → g x ≤ H)
    {R err : ℝ} (hR : 0 ≤ R)
    (hdegree : ((∑ j, b j) : ℕ) + H + (↑(Fintype.card J+1) : ℝ)*w ≤ R)
    (hlocal : ((rectangle b i w H fit ∩ D).card : ℝ) ≤
      (∑ u ∈ rectangle b i w H fit, drop g i u) + err) :
    R*(D.card : ℝ) + (w : ℝ)*((w : ℝ)^(Fintype.card J)-err) ≤
      (∑ u ∈ D, degree u) + R^(Fintype.card J+1)/(↑(Fintype.card J+1).factorial : ℝ) := by
  let Q := rectangle b i w H fit
  have hQ (u) (hu : u ∈ Q) : degree u + w ≤ R := by
    have h := rectangle_degree b i w H fit hu
    push_cast at hdegree h
    linarith only [h,hdegree]
  have hupper := missing_charge D Q hR hQ
  have hcard : ((Q \ D).card : ℝ) + ((Q ∩ D).card : ℝ) =
      (w : ℝ)^(Fintype.card J-1)*((H : ℝ)+w) := by
    exact_mod_cast (card_sdiff_add_card_inter Q D).trans (rectangle_card b i w H fit)
  have hlocal' : ((Q ∩ D).card : ℝ) ≤ (w : ℝ)^(Fintype.card J-1)*H + err :=
    hlocal.trans (add_le_add (sum_drop b i w H fit g hg hcap) (le_refl _))
  have hcardPos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨i⟩
  have hmiss : (w : ℝ)^(Fintype.card J) - err ≤ ((Q \ D).card : ℝ) := by
    rw [show Fintype.card J = (Fintype.card J-1)+1 by omega,pow_succ]
    nlinarith only [hcard,hlocal']
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hmiss (Nat.cast_nonneg _))).trans hupper

/-- The grid moment in the assignment theorem covers the right-endpoint
degree on every occupied site. -/
theorem degree_le_volume {p q N d : ℕ} (D : Finset (MeshCharge.Grid p q N))
    (A B : MeshCharge.Grid p q N → ℕ) (hd : 0 < d)
    (hA : ∀ u ∈ D, d ≤ A u) (hB : ∀ u ∈ D, d ≤ B u) :
    ∑ u ∈ D, degree u ≤ MeshCharge.volume D A B d := by
  unfold MeshCharge.volume
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro u hu
  rw [degree,Fintype.sum_sum_type]
  change (MeshCharge.X u + MeshCharge.Y u)*(d : ℝ) ≤ _
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hA u hu) ?_)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hB u hu) ?_)
  · unfold MeshCharge.X
    positivity
  · unfold MeshCharge.Y
    positivity

/-- A positive area deficit gives a strict energy gap whenever the
single-copy rounding error is below the displayed tolerance. -/
theorem energy_gap {E area H err ε : ℝ} {r : ℕ}
    (hr : 0 < r) (hE : 0 ≤ E) (hH : 0 < H) (ha : 0 ≤ area)
    (hε : 0 < ε) (hε₁ : ε ≤ 1/2)
    (harea : area ≤ (1-ε)*H)
    (herr : err ≤ (ε^2/(4*(r : ℝ)))*H^2/4)
    (hstable : (1-ε^2/(2*(r : ℝ)))*Real.sqrt (E/2)*H + err ≤ E →
      (1-ε)*2*E ≤ area^2) :
    E/2 < (1-ε^2/(4*(r : ℝ)))^2*H^2/4 := by
  let C := Real.sqrt (E/2)
  let θ := ε^2/(4*(r : ℝ))
  have hC : C^2 = E/2 := Real.sq_sqrt (by positivity)
  have hC₀ : 0 ≤ C := Real.sqrt_nonneg _
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hθ : 0 ≤ θ := by positivity
  have hθ₁ : θ ≤ ε/4 := by
    dsimp only [θ]
    apply (div_le_iff₀ (by positivity : 0 < 4*(r : ℝ))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr₁ hε.le,hε,hε₁]
  have hθhalf : θ ≤ 1/2 := by linarith
  by_contra! hfail
  change (1-θ)^2*H^2/4 ≤ E/2 at hfail
  have hCL : (1-θ)*H/2 ≤ C := by
    apply nonneg_le_nonneg_of_sq_le_sq hC₀
    rw [← pow_two,← pow_two,hC]
    convert hfail using 1
    ring
  have hCH : H^2/4 ≤ C*H := by
    have hu := mul_le_mul_of_nonneg_right hCL hH.le
    have ht := mul_le_mul_of_nonneg_right hθhalf (sq_nonneg H)
    nlinarith only [hu,ht]
  have herr' : err ≤ θ*C*H := by
    have ht := mul_le_mul_of_nonneg_left hCH hθ
    dsimp only [θ] at ht
    nlinarith only [herr,ht]
  have hn : (1-ε^2/(2*(r : ℝ)))*C*H + err ≤ E := by
    have hc := mul_le_mul_of_nonneg_right hCL (show 0 ≤ 2*C by positivity)
    have htwice : 1-ε^2/(2*(r : ℝ)) = 1-2*θ := by
      unfold θ
      ring
    rw [htwice]
    nlinarith only [hc,hC,herr']
  have hfinish := (hstable hn).trans (pow_le_pow_left₀ ha harea 2)
  have he' : 0 ≤ 1-ε := by linarith
  have ha' := mul_le_mul_of_nonneg_right hfail he'
  have hcancel : (1-θ)^2 ≤ 1-ε := by
    apply le_of_mul_le_mul_right _ (mul_pos (by linarith : 0 < 1-ε) (sq_pos_of_pos hH))
    nlinarith only [hfinish,ha']
  nlinarith only [hcancel,hθ₁,hε,sq_nonneg θ]

/-- A missing term caps the height above its projected coordinates. -/
theorem height_cap {U : Type} {m e n : ℕ}
    (u : U ≃ Fin (m+1)) {O : Finset (Box.Idx U e n)} (hO : Box.Down O)
    {a : Box.Idx U e n} (ha : a ∉ O) {x : Fin m → ℕ} (hx : Mesh.Staircase.base u a ≤ x) :
    Mesh.Staircase.height u O a.1 x ≤ Mesh.Staircase.last u a := by
  apply (Mesh.Staircase.height_antitone u hO hx).trans
  exact le_of_not_gt (fun h => ha ((Mesh.Staircase.mem_iff_lt_height u hO a).mpr h))

end HilbertQuarter.MeshRigidity
