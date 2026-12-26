import HilbertMax.Exchange
import HilbertMax.Weights
import HilbertMax.StairTangent

/-!
# A monomial ideal with at least the original tangent dimension

A weight-optimal basis is triangular, so it forms a downset and admits
the specialization theorem. Reverse total degree makes the construction
preserve the largest degree of a nonzero monomial class.
-/

noncomputable section
namespace HilbertMax
open Module Finset
set_option synthInstance.maxHeartbeats 100000

variable {r M : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)} {D : Finset (Exp r)}
    {w : Exp r →+ ℕ}

def Optimal (I : Ideal (Poly K r)) (D : Finset (Exp r)) (w : Exp r →+ ℕ) : Prop :=
  ∀ E, Nonempty (Frame I E) → ∑ a ∈ E, w a ≤ ∑ a ∈ D, w a

theorem optimal_exists (h : Vanish I M) (w : Exp r →+ ℕ) :
    ∃ D : Finset (Exp r), Nonempty (Frame I D) ∧ Optimal I D w := by
  classical
  let S := (simplex r M).powerset.filter (fun E => Nonempty (Frame I E))
  have hs (E : Finset (Exp r)) : E ∈ S ↔ Nonempty (Frame I E) := by
    unfold S
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun ⟨B⟩ => ⟨B.subset_simplex h,⟨B⟩⟩⟩
  obtain ⟨D,hD⟩ := exists_frame h
  obtain ⟨E,hE,hmax⟩ := S.exists_max_image (fun C => ∑ a ∈ C,w a) ⟨D,(hs D).mpr hD⟩
  exact ⟨E,(hs E).mp hE,fun T hT => hmax T ((hs T).mpr hT)⟩

namespace Frame
variable (B : Frame I D)

theorem triangular_of_optimal (hI : Vanish I M) (hw : OrderedWeight M w) (ho : Optimal I D w) :
    B.Triangular w := by
  intro a b h
  by_cases ha : a ∈ D
  · left
    have he := B.reduction_mem ⟨a,ha⟩ b
    by_contra hn
    exact h (he.trans (ite_eq_right (fun h' => hn (congrArg Subtype.val h'))))
  have hs : a ∈ simplex r M := by
    by_contra hn
    have hz := hI a (le_of_not_gt (fun h => hn (mem_simplex.mpr h)))
    exact h (by change B.coord (label I a) b = 0; rw [hz,map_zero,Pi.zero_apply])
  have hm := ho _ (B.exchange a ha b h)
  rw [sum_insert (fun h => ha (mem_of_mem_erase h))] at hm
  have hsum := add_sum_erase D w b.property
  exact Or.inr (lt_of_le_of_ne (by omega)
    (fun e => ha ((hw.inj hs (B.subset_simplex hI b.property) e).symm ▸ b.property)))

theorem lower (ht : B.Triangular w) : IsLowerSet (↑D : Set (Exp r)) := by
  intro z a haz hz
  obtain ⟨d,rfl⟩ := exists_add_of_le haz
  by_contra ha
  let b : D := ⟨a+d,hz⟩
  have h := B.mul_formula d (quo I (mon K a)) b
  rw [← quo_mul,mul_comm,← mon_add] at h
  have h1 : B.coord (quo I (mon K (a+d))) b = 1 :=
    (B.coord_mon b b).trans (ite_eq_left rfl)
  rw [h1] at h
  apply one_ne_zero (α := K)
  rw [h]
  apply sum_eq_zero
  intro u _
  change B.reduction a u * B.reduction (u.val+d) b = 0
  by_contra hn
  obtain ⟨hu,hb⟩ := mul_ne_zero_iff.mp hn
  have he := (ht _ _ hu).resolve_left (fun h => ha (h ▸ u.property))
  have hh : w (a+d) < w (u.val+d) := by rw [map_add,map_add]; omega
  rcases ht _ _ hb with he'|he'
  · exact hh.ne (congrArg w he'.symm)
  exact (not_lt.mpr hh.le) he'

theorem vanish_of_triangular (hI : Vanish I M) (hw : OrderedWeight M w) (ht : B.Triangular w)
    {k : ℕ} (hd : ∀ a ∈ D, deg a < k) : Vanish I k := by
  intro a ha
  rw [B.label_expansion]
  apply sum_eq_zero
  intro u _
  have hb := hd u.val u.property
  have hu := mem_simplex.mp (B.subset_simplex hI u.property)
  have hlt := hw.degree u.val a hu (hb.trans_le ha)
  have hz : B.reduction a u = 0 := by
    by_contra hne
    rcases ht _ _ hne with he|he
    · exact hlt.ne (congrArg w he.symm)
    exact (not_lt.mpr hlt.le) he
  rw [hz,zero_smul]

end Frame

theorem monomial_max (hI : Vanish I M) (hw : OrderedWeight M w) :
    ∃ D : Finset (Exp r), IsLowerSet (↑D : Set (Exp r)) ∧ D ⊆ simplex r M ∧
      D.card = lengthK I ∧ tang I ≤ finrank K (arrows K D) ∧
      (∀ k, (∀ a ∈ D, deg a < k) → Vanish I k) ∧
      Optimal I D w := by
  obtain ⟨D,⟨B⟩,ho⟩ := optimal_exists hI w
  have ht := B.triangular_of_optimal hI hw ho
  have hl := B.lower ht
  exact ⟨D,hl,B.subset_simplex hI,B.length_eq.symm,
    B.specialize w hl ht hI.punctual,fun _ => B.vanish_of_triangular hI hw ht,ho⟩

theorem stair_tangent (K : Type*) [Field K] (hl : IsLowerSet (↑D : Set (Exp r))) :
    tang (stairIdeal K D hl) = finrank K (arrows K D) :=
  le_antisymm (stair_specialize K hl) (arrows_le_tang hl K)

end HilbertMax
