import MeshCentralCapacity
import MeshPositiveChoices
import MeshPositiveScales

/-! # Positive capacity data from a ready central parent -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Mesh
open Box Sample Branch Staircase
namespace CentralReady

variable {U : Type} [Fintype U] [DecidableEq U] {p q e n k j w : ℕ}
  {u : U ≃ Fin (p + (q+1) + 1)} {S : Finset (Idx U e n)}
  {g : Point (Fin (p+(q+1))) → ℕ} (T : CentralReady u S g k j w)

omit [Fintype U] [DecidableEq U] in
theorem parent_bounds {P : Parent (p+(q+1)) k j} {x : S}
    (hx : T.cells.owner x = (P, none)) (i : Fin (p+(q+1))) :
    T.layout.parentOrigin P i ≤ base u x.val i ∧
      base u x.val i < T.layout.parentOrigin P i + k*w := by
  have hb := T.layout.local_box x i
  rw [(T.owner_core hx).1] at hb
  have hm := Nat.mul_le_mul_right w (Nat.succ_le_of_lt ((T.layout.localDigit x) i).isLt)
  rw [Nat.succ_mul] at hm
  simp only [child] at hb
  omega

def denominator (s : ℕ) : ℕ := 2 ^ (s+1)

structure PositiveData (P : Parent (p+(q+1)) k j) (s : ℕ) (M ε η : ℝ) where
  extension : ℕ
  out : Fin (p+(q+1)) → ℝ
  a : Slope
  b : Slope
  err : ℝ
  low : ∀ i, 1 ≤ out i
  fit_low : ∀ i, 1-ε ≤ T.fit P i
  den : a.d = denominator s ∧ b.d = denominator s
  nums : denominator s ≤ a.a ∧ denominator s ≤ b.a
  upper : (a.a : ℝ) ≤ (denominator s : ℝ) * (M+ε) ∧
    (b.a : ℝ) ≤ (denominator s : ℝ) * (M+ε)
  allowed : ∀ side : Bool, Allowed (integralWeights u (denominator s) out) (if side then a else b) side
  leftPrice : ∀ i : Fin p,
    (a.a : ℝ) / (denominator s : ℝ) ≤ T.fit P (Fin.castAdd (q+1) i) + ε
  rightPrice : ∀ i : Fin (q+1),
    (b.a : ℝ) / (denominator s : ℝ) ≤ T.fit P (Fin.natAdd p i) + ε
  spill : (extension : ℝ) + (denominator s : ℝ) ≤ η * ((k*w : ℕ) : ℝ)
  strip : ∀ x : S, T.cells.owner x = (P, none) →
    |affineValue (chartWeights u out) x.val -
      chartLevel (fun y => (g y : ℝ)) w (T.layout.parentOrigin P) out| ≤ err
  budget : 2 * (denominator s : ℝ) * err + ((p+(q+1) : ℕ) : ℝ) * ((k*w : ℕ) : ℝ) ≤
    (denominator s : ℝ) * extension

namespace PositiveData
variable {T} {P : Parent (p+(q+1)) k j} {s : ℕ} {M ε η : ℝ}

/-- Use the full parent width in the price grid and in the slice bound.
The occupied terms are confined to the core of this parent. -/
def label (D : T.PositiveData P s M ε η)
    (side : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s)) → Bool) :
    T.cells.LabelData (P, none) :=
  Cells.LabelData.positiveParent u (chartVector u (T.layout.parentOrigin P) 0) s (k*w)
    D.extension ⟨0, by omega⟩ D.out D.a D.b side (η := 0) (by simp)
    (fun i => by simpa using D.low i) D.strip (by
      intro x hx l hl
      have he : u l ≠ Fin.last (p+(q+1)) := fun he => hl (u.eq_symm_apply.mpr he)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr he
      rw [← u.symm_apply_apply l, ← hi, chartVector_base]
      exact T.parent_bounds hx i)
    (by simpa [denominator] using D.budget) D.allowed

omit [DecidableEq U] in
@[simp] theorem label_copies (D : T.PositiveData P s M ε η)
    (side : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s)) → Bool) :
    (D.label side).copies = positiveCopies (p+(q+1)) (k*w) D.extension (denominator s) := rfl

omit [DecidableEq U] in
@[simp] theorem label_side (D : T.PositiveData P s M ε η)
    (side : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s)) → Bool)
    (i : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s))) :
    (D.label side).side i = side i := rfl

omit [DecidableEq U] in
@[simp] theorem label_slope (D : T.PositiveData P s M ε η)
    (side : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s)) → Bool)
    (i : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s))) :
    (D.label side).slopes i = if side i then D.a else D.b := rfl

omit [DecidableEq U] in
theorem emission (D : T.PositiveData P s M ε η)
    (side : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s)) → Bool) :
    ∃ Z : T.cells.LabelData (P,none),
      ∃ key : Fin (positiveCopies (p+(q+1)) (k*w) D.extension (denominator s)) ≃ Fin Z.copies,
        (∀ i, Z.slopes (key i) = if side i then D.a else D.b) ∧
        ∀ i, Z.side (key i) = side i :=
  ⟨D.label side, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

omit [DecidableEq U] in
theorem spill_ratio (D : T.PositiveData P s M ε η) :
    ((D.extension : ℝ) + (denominator s : ℝ)) / ((k*w : ℕ) : ℝ) ≤ η :=
  (div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos T.layout.posChildren T.layout.posWidth))).2 D.spill

end PositiveData
end CentralReady
end HilbertQuarter.Mesh

namespace HilbertQuarter.Mesh
open scoped BigOperators
open Staircase

structure CentralPositiveScales (m : ℕ) (μ M ε η : ℝ) where
  s : ℕ
  K₀ : ℕ
  P₀ : ℕ
  κ : ℝ
  τ : ℝ
  posK : 0 < K₀
  posP : 0 < P₀
  posκ : 0 < κ
  nonnegτ : 0 ≤ τ
  price : τ + 1 / (CentralReady.denominator s : ℝ) ≤ ε
  choose : ∀ {P w ρ : ℕ} {err : ℝ}, P₀ ≤ P → (w : ℝ) ≤ (P : ℝ) / K₀ →
    0 ≤ err → err ≤ κ * (P : ℝ) → (ρ : ℝ) ≤ κ * (P : ℝ) →
    ∃ W B E : ℕ, 0 < B ∧ 8 * (W + 2 * B + w) ≤ P ∧
      2*err+1+M*(B : ℝ) ≤ μ*(W : ℝ) ∧
      (((W + 2*B : ℕ) : ℝ)) + 2*err ≤ (((P / 4 : ℕ) : ℝ))*μ ∧
      4*(2*(err+1)+M)/(B : ℝ) ≤ τ ∧
      2*(CentralReady.denominator s : ℝ)*
        (err + ρ + (m : ℝ)*((ρ : ℝ)*M) + (m : ℝ)*(τ*(P : ℝ))) + (m : ℝ)*P ≤
          (CentralReady.denominator s : ℝ)*E ∧
      (E : ℝ) + (CentralReady.denominator s : ℝ) ≤ η*(P : ℝ)

private theorem denominator_large {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℕ, 1 / (CentralReady.denominator s : ℝ) ≤ δ := by
  obtain ⟨s, hs⟩ := exists_nat_ge (1 / δ)
  have hn : s ≤ CentralReady.denominator s := by
    unfold CentralReady.denominator
    exact (Nat.le_succ s).trans (Nat.lt_two_pow_self (n := s+1)).le
  have h : 1 / δ ≤ (CentralReady.denominator s : ℝ) := hs.trans (by exact_mod_cast hn)
  have hd : (0 : ℝ) < CentralReady.denominator s := by unfold CentralReady.denominator; positivity
  exact ⟨s, (div_le_iff₀ hd).mpr ((div_le_iff₀ hδ).mp h |>.trans_eq (mul_comm _ _))⟩

/-- All the positive-parent parameters are chosen before the field and mesh. -/
theorem central_positive_scales {m : ℕ} (hm : 0 < m) {μ M ε η : ℝ}
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hM : 1 ≤ M) (hε : 0 < ε) (hη : 0 < η) :
    Nonempty (CentralPositiveScales m μ M ε η) := by
  let τ := min (ε/2) (η/(64*(m : ℝ)))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτε : τ ≤ ε/2 := min_le_left _ _
  have hmτ : (m : ℝ) * τ ≤ η/64 := by
    have he := (le_div_iff₀ (show (0 : ℝ) < 64*(m : ℝ) by positivity)).mp
      (min_le_right (ε/2) (η/(64*(m : ℝ))))
    linarith only [he]
  obtain ⟨s, hdτ⟩ := denominator_large hτ
  let d := CentralReady.denominator s
  have hd : (0 : ℝ) < d := by unfold d CentralReady.denominator; positivity
  have hdτ' : 1 / (d : ℝ) ≤ τ := hdτ
  obtain ⟨κ₀,hκ₀,K₀,P₀,hK₀,hP₀,hparam⟩ := positive_parent_parameters hμ hμ₁ hM hτ
  let C := 1 + (m : ℝ)*M
  have hC : 0 < C := by unfold C; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith [mul_nonneg hm'.le (show 0 ≤ M by linarith)]
  let κ := min κ₀ (η/(64*C))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hCκ : C*κ ≤ η/64 := by
    have he := (le_div_iff₀ (show 0 < 64*C by positivity)).mp (min_le_right κ₀ (η/(64*C)))
    linarith only [he]
  have hκη : κ ≤ η/64 := by
    have h := mul_le_mul_of_nonneg_right hC₁ hκ.le
    rw [one_mul] at h
    exact h.trans hCκ
  obtain ⟨Q₀,hQ₀⟩ := exists_nat_ge (8*((d : ℝ)+1)/η)
  refine ⟨⟨s,K₀,max P₀ Q₀,κ,τ,hK₀,hP₀.trans_le (le_max_left _ _),hκ,hτ.le,
    by change τ+1/(d : ℝ) ≤ ε; linarith,?_⟩⟩
  intro P w ρ err hP hw herr herrκ hρ
  have hP₀P : P₀ ≤ P := (le_max_left _ _).trans hP
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP₀.trans_le hP₀P
  have hscale : (d : ℝ)+1 ≤ η*(P : ℝ)/8 := by
    have h := hQ₀.trans (show (Q₀ : ℝ) ≤ P by exact_mod_cast (le_max_right P₀ Q₀).trans hP)
    have hh := (div_le_iff₀ hη).mp h
    linarith only [hh]
  obtain ⟨W,B,_,hB,hfrac,hroom,hshift,htol⟩ := hparam P w err hP₀P hw
    (herrκ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hPpos.le))
  let fitErr := err + ρ + (m : ℝ)*((ρ : ℝ)*M) + (m : ℝ)*(τ*(P : ℝ))
  have hfitErr : fitErr ≤ 3*(η/64)*(P : ℝ) := by
    have herr' := herrκ.trans (mul_le_mul_of_nonneg_right hκη hPpos.le)
    have hρ' := mul_le_mul_of_nonneg_left hρ hC.le
    have hρ'' := mul_le_mul_of_nonneg_right hCκ hPpos.le
    have hmτ' := mul_le_mul_of_nonneg_right hmτ hPpos.le
    dsimp [fitErr, C] at *
    nlinarith only [herr',hρ',hρ'',hmτ']
  let charge := 2*fitErr + (m : ℝ)*P/d
  let E := ⌈charge⌉₊
  have hcharge : 0 ≤ charge := by
    dsimp [charge, fitErr]
    positivity
  have hround := Nat.le_ceil charge
  have hround' := Nat.ceil_lt_add_one hcharge
  have hmInv : (m : ℝ) * P / d ≤ (η/64)*(P : ℝ) := by
    have he := mul_le_mul_of_nonneg_left hdτ' (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
    have he' := mul_le_mul_of_nonneg_right (he.trans hmτ) hPpos.le
    convert he' using 1
    ring
  refine ⟨W,B,E,hB,hfrac,hroom,hshift,htol,?_,?_⟩
  · change 2 * (d : ℝ) * fitErr + (m : ℝ)*P ≤ (d : ℝ)*E
    calc
      _ = (d : ℝ)*charge := by dsimp [charge]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hround hd.le
  · change (E : ℝ) + (d : ℝ) ≤ η*(P : ℝ)
    have he : (E : ℝ) < 2*fitErr + (m : ℝ)*P/d + 1 := hround'
    nlinarith only [he,hfitErr,hmInv,hscale,mul_nonneg hη.le hPpos.le]

end HilbertQuarter.Mesh

namespace HilbertQuarter.Mesh
open scoped Classical BigOperators
open Box Staircase
namespace CentralPositiveScales

theorem child_width {m k w : ℕ} {μ M ε η : ℝ} (A : CentralPositiveScales m μ M ε η)
    (hk : A.K₀ ≤ k) : (w : ℝ) ≤ ((k*w : ℕ) : ℝ) / A.K₀ := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr A.posK)).2
  rw [mul_comm]
  exact_mod_cast Nat.mul_le_mul_right w hk

variable {U K : Type} [Fintype U] [DecidableEq U] [Field K] {p q e n k j w : ℕ}
  {u : U ≃ Fin (p+(q+1)+1)} {S O : Finset (Idx U e n)} {l : Fin e}

/-- Turn any nonflat good parent into the positive label constructor.
The side assignment may be chosen jointly with the other positive parents. -/
theorem positive_data_of_ready {μ M ε η : ℝ} (A : CentralPositiveScales (p+(q+1)) μ M ε η)
    (T : CentralReady u S (height u O l) k j w)
    (hO : Down O) (hBorel : Borel K u O) (hp : 0 < p)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hM : 1 ≤ M)
    (hP : A.P₀ ≤ k*w) (hw : (w : ℝ) ≤ ((k*w : ℕ) : ℝ) / A.K₀)
    (herr₀ : 0 ≤ T.err) (herr : T.err ≤ A.κ*((k*w : ℕ) : ℝ))
    (hρ : (T.radius : ℝ) ≤ A.κ*((k*w : ℕ) : ℝ))
    (P : Parent (p+(q+1)) k j) (hgood : T.good P) (hnonflat : ¬ T.small μ P)
    (hfitmax : ∀ i, T.fit P i ≤ M)
    (htrunc : ∀ i, T.layout.parentOrigin P i + k*w ≤ n)
    (hcap : height u O l (fun i => T.layout.parentOrigin P i + (k*w)/2) + (k*w)/8 < n) :
    Nonempty (T.PositiveData P A.s M ε η) := by
  let a := T.layout.parentOrigin P
  let L := k*w
  let d := CentralReady.denominator A.s
  have hd : (0 : ℝ) < d := by unfold d CentralReady.denominator; positivity
  obtain ⟨W,B,E,hB,hfrac,hroom,hshift,htol,hbudget,hspill⟩ := A.choose hP hw herr₀ herr hρ
  obtain ⟨k₀,hk₀⟩ := T.nonflat_direction hnonflat
  have hv : ∀ i, 0 ≤ T.fit P i ∧ T.fit P i ≤ M :=
    fun i => ⟨(T.fit_bounds P i).1, hfitmax i⟩
  have hcap' : height u O l (fun i => a i + L/2) + (W+2*B) < n := by
    change height u O l (fun i => T.layout.parentOrigin P i + (k*w)/2) + (W+2*B) < n
    exact (Nat.add_le_add_left (show W+2*B ≤ (k*w)/8 by omega) _).trans_lt hcap
  obtain ⟨hlow,horder⟩ := positive_parent_center u hO hBorel a w L W B T.layout.posWidth hB
    k₀ (T.fit P) hμ hμ₁ hM herr₀ hv hk₀ hfrac htrunc hcap' hroom hshift
    (fun x hx => T.approx P hgood x hx)
  obtain ⟨out,_,hout,a₁,b₁,ha,hb,hda,hdb,hMa,hMb,hallowed,hA,hB'⟩ :=
    positive_choices_of_fit u A.s (T.fit P) A.nonnegτ
      (fun i => by linarith only [hlow i,htol]) hfitmax
      (fun i i' hi => by linarith only [horder i i' hi,htol]) hp
  let err := T.stripRadius M + ((p+(q+1) : ℕ) : ℝ)*(A.τ*(L : ℝ))
  have hup : (d : ℝ)*(M+A.τ)+1 ≤ (d : ℝ)*(M+ε) := by
    calc
      _ = (d : ℝ)*(M+(A.τ+1/(d : ℝ))) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl A.price) hd.le
  refine ⟨⟨E,out,a₁,b₁,err,(fun i => (hout i).1),?_,⟨ha,hb⟩,⟨hda,hdb⟩,
    ⟨hMa.trans hup,hMb.trans hup⟩,hallowed,?_,?_,hspill,?_,hbudget⟩⟩
  · intro i
    have hi : 0 ≤ 1/(CentralReady.denominator A.s : ℝ) :=
      div_nonneg (by norm_num) hd.le
    linarith only [hlow i,htol,A.price,hi]
  · intro i
    exact (hA i).trans (add_le_add le_rfl A.price)
  · intro i
    exact (hB' i).trans (add_le_add le_rfl A.price)
  · intro x hx
    have hdist (i : Fin (p+(q+1))) : |(base u x.val i : ℝ) - (a i : ℝ)| ≤ (L : ℝ) := by
      obtain ⟨hl,hr⟩ := T.parent_bounds hx i
      have hl' : (a i : ℝ) ≤ (base u x.val i : ℝ) := by exact_mod_cast hl
      have hr' : (base u x.val i : ℝ) ≤ (a i : ℝ) + (L : ℝ) := by exact_mod_cast hr.le
      rw [abs_of_nonneg (sub_nonneg.mpr hl')]
      linarith only [hr']
    have he (i : Fin (p+(q+1))) : |out i - T.fit P i| ≤ A.τ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hout i).2.1)]
      linarith only [(hout i).2.2]
    exact fitted_strip_perturb u (fun y => (height u O l y : ℝ)) w a (T.fit P) out x.val
      he hdist (T.core_strip hx hfitmax)

end CentralPositiveScales
end HilbertQuarter.Mesh
