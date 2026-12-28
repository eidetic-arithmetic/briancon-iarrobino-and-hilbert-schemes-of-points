import BoxGrid
import MeshBorel
import MeshCubes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Height and volume of a finite staircase

The height is the number of standard exponents in a vertical column. The
coordinate equivalence is kept explicit so the height chart respects the
same order as the Borel moves.
-/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Mesh.Staircase
open Box

variable {U : Type} {m e n : ℕ}
  (u : U ≃ Fin (m + 1))

/-- Projection to all coordinates except the last in the Borel order. -/
def base (b : Idx U e n) : Point (Fin m) :=
  fun i => (b.2 (u.symm i.castSucc)).val

def last (b : Idx U e n) : ℕ := (b.2 (u.symm (Fin.last m))).val

private def pack (j : Fin e) (x : Fin m → Fin n) (z : Fin n) : Idx U e n :=
  (j, fun l => Fin.snoc (α := fun _ : Fin (m + 1) => Fin n) x z (u l))

@[simp] private theorem base_pack (j : Fin e) (x : Fin m → Fin n) (z : Fin n) :
    base u (pack u j x z) = fun i => (x i).val := by
  funext i
  simp [base, pack]

@[simp] private theorem last_pack (j : Fin e) (x : Fin m → Fin n) (z : Fin n) :
    last u (pack u j x z) = z.val := by
  simp [last, pack]

private theorem below_iff {a b : Idx U e n} :
    Below a b ↔ a.1 = b.1 ∧ base u a ≤ base u b ∧ last u a ≤ last u b := by
  constructor
  · intro h
    exact ⟨h.1, fun i => h.2 _, h.2 _⟩
  · rintro ⟨hj, hx, hz⟩
    refine ⟨hj, fun l => ?_⟩
    rw [← u.symm_apply_apply l]
    refine Fin.lastCases ?_ (fun i => ?_) (u l)
    · exact hz
    · exact hx i

variable (O : Finset (Idx U e n)) (j : Fin e)

/-- The first omitted exponent, with zero height above an empty column. -/
def height (x : Point (Fin m)) : ℕ :=
  (O.filter fun b => b.1 = j ∧ base u b = x).sup fun b => last u b + 1

theorem height_le (x : Point (Fin m)) : height u O j x ≤ n := by
  refine Finset.sup_le_iff.mpr fun b _ => ?_
  exact Nat.succ_le_of_lt (b.2 _).isLt

theorem lt_height_iff {x : Point (Fin m)} {z : ℕ} :
    z < height u O j x ↔ ∃ b ∈ O, b.1 = j ∧ base u b = x ∧ z ≤ last u b := by
  unfold height
  rw [Finset.lt_sup_iff]
  constructor
  · rintro ⟨b, hb, hlt⟩
    obtain ⟨hmem, hj, hx⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hmem, hj, hx, Nat.le_of_lt_succ hlt⟩
  · rintro ⟨b, hb, hj, hx, hz⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hj, hx⟩, Nat.lt_succ_of_le hz⟩

variable {O j}

theorem mem_iff_lt_height (hO : Down O) (b : Idx U e n) :
    b ∈ O ↔ last u b < height u O b.1 (base u b) := by
  rw [lt_height_iff]
  constructor
  · intro hb
    exact ⟨b, hb, rfl, rfl, le_rfl⟩
  · rintro ⟨a, ha, hj, hx, hz⟩
    apply hO (y := a) ?_ ha
    exact (below_iff u).mpr ⟨hj.symm, by rw [hx], hz⟩

theorem height_antitone (hO : Down O) : Antitone (height u O j) := by
  intro x y hxy
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨b, hb, hj, hy, hz⟩ := (lt_height_iff u O j).1 hlt
  let x' : Fin m → Fin n := fun i => ⟨x i, (hxy i).trans_lt (hy ▸ (b.2 _).isLt)⟩
  let a := pack u j x' (b.2 (u.symm (Fin.last m)))
  have hx : base u a = x := base_pack u j x' _
  have ha : a ∈ O := hO (y := b) ((below_iff u).mpr
    ⟨hj.symm, by rw [hx, hy]; exact hxy, by rw [last_pack]; rfl⟩) hb
  have hc := (mem_iff_lt_height u hO a).mp ha
  rw [hx, last_pack] at hc
  exact (Nat.not_lt_of_ge hz) hc

theorem height_zero_of_large {x : Point (Fin m)} {i : Fin m} (hi : n ≤ x i) :
    height u O j x = 0 := by
  refine Nat.eq_zero_of_not_pos fun h => ?_
  obtain ⟨b, _, _, hx, _⟩ := (lt_height_iff u O j).mp h
  exact (hi.trans_lt (hx ▸ (b.2 (u.symm i.castSucc)).isLt)).false

/-- Fubini on the bounded lattice box. Every standard term corresponds
to a horizontal tuple and a smaller vertical coordinate. -/
theorem volume (hO : Down O) :
    ∑ x : Fin m → Fin n, height u O j (fun i => (x i).val) = Box.size O j := by
  let X := Fin m → Fin n
  let H (x : X) := height u O j (fun i => (x i).val)
  let T := (x : X) × Fin (H x)
  let f (a : T) : Idx U e n :=
    pack u j a.1 ⟨a.2.val, a.2.isLt.trans_le (height_le u O j _)⟩
  have hf (a : T) : f a ∈ Box.fiber O j := by
    refine Finset.mem_filter.mpr ⟨(mem_iff_lt_height u hO _).mpr ?_, rfl⟩
    change last u (f a) < height u O j (base u (f a))
    simpa only [f, H, base_pack, last_pack] using a.2.isLt
  let f' (a : T) : ↥(Box.fiber O j) := ⟨f a, hf a⟩
  have hfi : Function.Injective f' := by
    intro a b hab
    have h := congrArg Subtype.val hab
    have hx : a.1 = b.1 := by
      funext i
      apply Fin.ext
      have he := congrArg (fun z => base u z i) h
      simpa [f', f] using he
    cases a with
    | mk xa za =>
      cases b with
      | mk xb zb =>
        dsimp only at hx
        subst xb
        congr 1
        apply Fin.ext
        have he := congrArg (last u) h
        simpa [f', f] using he
  have hfs : Function.Surjective f' := by
    intro a
    obtain ⟨ha, hj⟩ := Finset.mem_filter.mp a.property
    let x : X := fun i => a.val.2 (u.symm i.castSucc)
    let z : Fin (H x) := ⟨last u a.val, by
      have he := (mem_iff_lt_height u hO a.val).mp ha
      rw [hj] at he
      exact he⟩
    refine ⟨⟨x,z⟩, Subtype.ext (Prod.ext hj.symm (funext fun l => ?_))⟩
    change Fin.snoc (α := fun _ : Fin (m + 1) => Fin n) x (⟨last u a.val, _⟩ : Fin n) (u l) = a.val.2 l
    rw [← u.symm_apply_apply l]
    refine Fin.lastCases ?_ (fun i => ?_) (u l)
    · simp [last]
    · simp [x]
  have hc := Fintype.card_congr (Equiv.ofBijective f' ⟨hfi, hfs⟩)
  simpa [T, H, X, Fintype.card_sigma] using hc

section Weighted

variable {R : Type*} [CommRing R]

private theorem weighted_telescope (g : ℕ → R) (N : ℕ) :
    (∑ t ∈ Finset.range N, ((t : R) + 1) * (g t - g (t + 1))) + (N : R) * g N =
      ∑ t ∈ Finset.range N, g t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := g), Nat.cast_succ]
    linear_combination ih

private theorem sum_axis {d : ℕ} (i : Fin (d+1)) (f : (Fin (d+1) → Fin n) → R) :
    (∑ x, f x) = ∑ y : Fin d → Fin n, ∑ t : Fin n, f (i.insertNth t y) := by
  let E := (Equiv.prodComm (Fin d → Fin n) (Fin n)).trans
    (Fin.insertNthEquiv (fun _ => Fin n) i)
  calc
    _ = ∑ p : (Fin d → Fin n) × Fin n, f (E p) :=
      (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

/-- The right-endpoint weighted drop in each horizontal direction has
exactly the same total as the volume. -/
theorem weighted_drop (hO : Down O) (i : Fin m) :
    (∑ x : Fin m → Fin n, ((x i).val + 1 : R) *
      ((height u O j (fun l => (x l).val) : R) -
        (height u O j (step (fun l => (x l).val) i) : R))) = (Box.size O j : R) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ d =>
    let g (x : Point (Fin (d+1))) : R := height u O j x
    have hv : (∑ x : Fin (d+1) → Fin n, g (fun l => (x l).val)) = (Box.size O j : R) := by
      dsimp [g]
      rw [← Nat.cast_sum, volume u (j := j) hO]
    rw [← hv, sum_axis i, sum_axis i]
    apply Finset.sum_congr rfl
    intro y _
    let q (t : ℕ) : Point (Fin (d+1)) := i.insertNth t (fun j => (y j).val)
    have hq (t : Fin n) : (fun l => ((i.insertNth (α := fun _ => Fin n) t y l : Fin n).val)) = q t.val := by
      apply (Fin.eq_insertNth_iff).2
      exact ⟨by simp, by funext l; simp [Fin.removeNth]⟩
    have hstep (t : ℕ) : step (q t) i = q (t+1) := by
      apply (Fin.eq_insertNth_iff).2
      refine ⟨by simp [step, q], ?_⟩
      funext l
      simp [step, q, Fin.removeNth, Fin.succAbove_ne]
    have hend : g (q n) = 0 := by
      have he : n ≤ q n i := by simp [q]
      simp [g, height_zero_of_large u he]
    change (∑ t : Fin n, (((i.insertNth (α := fun _ => Fin n) t y i : Fin n).val : R) + 1) *
        (g (fun l => ((i.insertNth (α := fun _ => Fin n) t y l : Fin n).val)) -
          g (step (fun l => ((i.insertNth (α := fun _ => Fin n) t y l : Fin n).val)) i))) =
      ∑ t : Fin n, g (fun l => ((i.insertNth (α := fun _ => Fin n) t y l : Fin n).val))
    simp only [Fin.insertNth_apply_same, hq, hstep]
    rw [Fin.sum_univ_eq_sum_range (fun t => ((t : R) + 1) * (g (q t) - g (q (t+1)))) n,
      Fin.sum_univ_eq_sum_range (fun t => g (q t)) n]
    simpa [Function.comp_def, hend] using weighted_telescope (g ∘ q) n

end Weighted

variable [Fintype U] [DecidableEq U]

/-- The entire rectangular box below the top of a nonempty column is
standard. In particular the total volume bounds its height. -/
theorem height_box_le (hO : Down O) (x : Point (Fin m)) :
    (∏ i, (x i + 1)) * height u O j x ≤ Box.size O j := by
  by_cases hzero : height u O j x = 0
  · simp [hzero]
  have hlt : height u O j x - 1 < height u O j x := by omega
  obtain ⟨b, hb, hj, hx, htop⟩ := (lt_height_iff u O j).mp hlt
  have hprod : (∏ l, ((b.2 l).val + 1)) =
      (∏ i, (x i + 1)) * (last u b + 1) := by
    calc
      _ = ∏ l : Fin (m+1), ((b.2 (u.symm l)).val + 1) :=
        Fintype.prod_equiv u _ _ (fun l => by simp)
      _ = _ := by
        rw [Fin.prod_univ_castSucc]
        change (∏ i : Fin m, (base u b i + 1)) * (last u b + 1) = _
        rw [hx]
  have hp := hO.product hb
  rw [hprod, hj] at hp
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hp

/-- Lower grid rounding produces an included point and upper grid rounding
lies at or above the first missing height, even if the latter rounding
leaves the truncation. -/
theorem band_bracket (D : ℕ) [NeZero D] (hO : Down O) {b : Idx U e n}
    (hb : b ∈ band O (grid D O)) :
    PowerGrid.root D (last u b) ^ D <
        height u O b.1 (fun i => PowerGrid.root D (base u b i) ^ D) ∧
      height u O b.1 (fun i => PowerGrid.ceil D (Box.size O b.1) (base u b i)) ≤
        PowerGrid.ceil D (Box.size O b.1) (last u b) := by
  constructor
  · have he := round_mem D hO (Finset.mem_filter.mp hb).1
    exact (mem_iff_lt_height u hO _).mp he
  · refine le_of_not_gt fun hlt => ?_
    obtain ⟨a, ha, hj, hx, hz⟩ := (lt_height_iff u O b.1).mp hlt
    apply upper_out D hO hb ha hj.symm
    intro l
    rw [← u.symm_apply_apply l]
    refine Fin.lastCases hz (fun i => ?_) (u l)
    exact (congrFun hx i).ge

section Slab

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {w : U → R} {c err : R} {a : Idx U e n} {W : ℕ}

omit [DecidableEq U] in
/-- A height estimate yields the two-sided slab test. The extra unit of
vertical weight accounts for the first missing integer height. -/
theorem affineSlab_of_height (hO : Down O) (hpos : 0 < w (u.symm (Fin.last m)))
    (hfit : ∀ b : Idx U e n, b.1 = a.1 →
      (∀ l, (a.2 l).val ≤ (b.2 l).val + W ∧ (b.2 l).val ≤ (a.2 l).val + W) →
      |affineValue w b + w (u.symm (Fin.last m)) *
        ((height u O b.1 (base u b) : R) - (last u b : R)) - c| ≤ err) :
    AffineSlab O a W w c (err + w (u.symm (Fin.last m))) := by
  intro b hb hnear
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hfit b hb hnear)
  constructor
  · intro hin
    apply (mem_iff_lt_height u hO b).mpr
    have hmul : w (u.symm (Fin.last m)) * 1 ≤ w (u.symm (Fin.last m)) *
        ((height u O b.1 (base u b) : R) - (last u b : R)) := by
      rw [mul_one]
      linarith
    have hcast := (mul_le_mul_iff_right₀ hpos).mp hmul
    have hz : ((last u b + 1 : ℕ) : R) ≤ (height u O b.1 (base u b) : R) := by
      push_cast
      linarith
    exact Nat.lt_of_succ_le (by exact_mod_cast hz)
  · intro hin
    have hlt := (mem_iff_lt_height u hO b).mp hin
    have hle : (last u b : R) ≤ (height u O b.1 (base u b) : R) := by exact_mod_cast hlt.le
    have hp := mul_nonneg hpos.le (sub_nonneg.mpr hle)
    linarith [hpos.le]

end Slab

end HilbertQuarter.Mesh.Staircase

namespace HilbertQuarter.PowerGrid

private theorem succ_pow_le (a d : ℕ) :
    (a + 1) ^ (d + 1) ≤ a ^ (d + 1) + (d + 1) * (a + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      (a + 1) ^ (d + 1 + 1) = (a + 1) * (a + 1) ^ (d + 1) := by rw [pow_succ']
      _ ≤ (a + 1) * (a ^ (d + 1) + (d + 1) * (a + 1) ^ d) :=
        Nat.mul_le_mul_left _ ih
      _ = a ^ (d + 1 + 1) + (a ^ (d + 1) + (d + 1) * (a + 1) ^ (d + 1)) := by
        simp only [pow_succ']
        ring
      _ ≤ a ^ (d + 1 + 1) + (a + 1) ^ (d + 1) + (d + 1) * (a + 1) ^ (d + 1) := by
        have h := Nat.pow_le_pow_left (show a ≤ a + 1 by omega) (d + 1)
        omega
      _ = a ^ (d + 1 + 1) + (d + 1 + 1) * (a + 1) ^ (d + 1) := by ring

/-- A common sublinear error for lower and upper power-grid rounding on
the whole interval `[0, C*N]`. The clipping endpoint is arbitrary. -/
theorem uniform_rounding (D : ℕ) [NeZero D] (C L : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ R : ℕ, L * R ≤ N ∧
      ∀ x ≤ C * N, ∀ h ≥ x,
        x ≤ root D x ^ D + R ∧ ceil D h x ≤ x + R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne D)
  let A := L * (d + 1) * 2 ^ d * (C + 1)
  let A₀ := max 1 A
  refine ⟨L * ((d + 1) * (A₀ + 1) ^ d), fun N hN => ?_⟩
  let k := root (d + 1) (C * N)
  let R := (d + 1) * (k + 1) ^ d
  have hR : L * R ≤ N := by
    by_cases hk : k < A₀
    · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_right hk.le _) _))).trans hN
    · have hk₀ : A₀ ≤ k := le_of_not_gt hk
      have hk₁ : 1 ≤ k := (le_max_left 1 A).trans hk₀
      have hAk : A ≤ k := (le_max_right 1 A).trans hk₀
      apply Nat.le_of_mul_le_mul_left (c := C+1) _ (Nat.succ_pos _)
      calc
        (C + 1) * (L * R) ≤ (C + 1) * (L * ((d + 1) * (2 * k) ^ d)) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by omega) _
        _ = A * k ^ d := by dsimp [A]; rw [mul_pow]; ring
        _ ≤ k * k ^ d := Nat.mul_le_mul_right _ hAk
        _ = k ^ (d + 1) := (pow_succ' _ _).symm
        _ ≤ C * N := lower (d + 1) _
        _ ≤ (C + 1) * N := Nat.mul_le_mul_right _ (Nat.le_succ C)
  refine ⟨R, hR, fun x hx h hh => ?_⟩
  let a := root (d + 1) x
  have ha : a ≤ k := root_mono (d + 1) hx
  have hp : (a + 1) ^ (d + 1) ≤ a ^ (d + 1) + R :=
    (succ_pow_le a d).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right ha _) _)) _)
  have hl := lower (d + 1) x
  have hu := upper (d + 1) x
  have hc : ceil (d + 1) h x ≤ (a + 1) ^ (d + 1) := min_le_right _ _
  have _ := ceil_ge (d + 1) hh
  exact ⟨hu.le.trans hp, hc.trans (hp.trans (Nat.add_le_add_right hl _))⟩

end HilbertQuarter.PowerGrid


namespace HilbertQuarter.Mesh.Staircase
open Box

variable {U : Type} [Fintype U] [DecidableEq U] {m e n : ℕ}
  (u : U ≃ Fin (m+1)) {O : Finset (Idx U e n)}

/-- All central band points are bracketed by an inner and an outer
height test at one common sublinear distance. -/
theorem band_near (D : ℕ) [NeZero D] (C L : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ R : ℕ, L * R ≤ N ∧
      ∀ {e' n' : ℕ} {O : Finset (Idx U e' n')}, Down O → ∀ {b : Idx U e' n'},
        b ∈ band O (grid D O) → (∀ l, (b.2 l).val ≤ C * N) →
          last u b < height u O b.1 (fun i => base u b i - R) + R ∧
          height u O b.1 (fun i => base u b i + R) ≤ last u b + R := by
  obtain ⟨N₀, huni⟩ := PowerGrid.uniform_rounding D C L
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨R, hR, hround⟩ := huni N hN
  refine ⟨R, hR, fun {e' n' O} hO {b} hb hcentral => ?_⟩
  have hlim l := Box.outer_lt D hO (Finset.mem_filter.mp hb).1 l
  have hleft (i : Fin m) : base u b i - R ≤ PowerGrid.root D (base u b i) ^ D := by
    have he := hround (base u b i) (hcentral _) (Box.size O b.1) (hlim _).le
    omega
  have hright (i : Fin m) :
      PowerGrid.ceil D (Box.size O b.1) (base u b i) ≤ base u b i + R :=
    (hround _ (hcentral _) _ (hlim _).le).2
  have hlast := hround (last u b) (hcentral _) (Box.size O b.1) (hlim _).le
  obtain ⟨h₁, h₂⟩ := band_bracket u D hO hb
  have hg := height_antitone u (j := b.1) hO
  exact ⟨hlast.1.trans_lt (Nat.add_lt_add_right (h₁.trans_le (hg hleft)) R),
    (hg hright).trans (h₂.trans hlast.2)⟩

end HilbertQuarter.Mesh.Staircase
