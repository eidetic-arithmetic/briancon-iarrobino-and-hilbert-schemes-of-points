import MeshDyadic
import MeshToScheme

/-!
# A uniform bound for positions of bounded volume
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Box Branch Sample
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {e n D : ℕ} [NeZero D]

def smallWidth (U : Type) [Fintype U] (D H : ℕ) :=
  H*(2^D)^Fintype.card U + 1

def smallCost (U : Type) [Fintype U] (D H : ℕ) : ℝ :=
  ((1+2*Fintype.card U)*smallWidth U D H : ℕ)^(Fintype.card U-1) * Real.sqrt 2

def oneCell (s : Finset (Idx U e n)) (l : Fin e)
    (hs : ∀ x ∈ s, x.1 = l) : Cells Unit s :=
  { owner := fun _ => ()
    potential := fun _ => 0
    pos := fun {x y} _ => (hs x.val x.property).trans (hs y.val y.property).symm
    mono := fun _ => le_rfl
    same := fun _ => ⟨fun _ => rfl,fun _ => rfl⟩ }

theorem small_plan (hr : 2 ≤ Fintype.card U) {O : Finset (Idx U e n)} (hO : Down O)
    {j : Fin e} {H : ℕ} (h : size O j ≤ H) :
    ∃ (P : Cells Unit (Fib (band O (grid D O)) j)) (T : P.Data),
      mass T.slopes T.side univ ≤ smallCost U D H := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  let i : U := Classical.choice inferInstance
  obtain ⟨k,hki⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card U) i
  have hik := hki.symm
  let s := Fib (band O (grid D O)) j
  let W := smallWidth U D H
  let w := fun _ : U => W
  let P := oneCell s j fun x hx => (mem_filter.mp hx).2
  have hW : 0 < W := by unfold W smallWidth; omega
  have hw (x : s) (u : U) : exponents x.val u < W := by
    have hx : x.val ∈ band O (grid D O) := (mem_filter.mp x.property).1
    have ht := (outer_product D hO (mem_filter.mp hx).1).trans
      (Nat.mul_le_mul_right _ ((position x).symm ▸ h))
    have hn : exponents x.val u + 1 ≤ ∏ i, (exponents x.val i+1) := by
      apply single_le_prod (f := fun i => exponents x.val i+1) _ (mem_univ u)
      exact fun _ _ => Nat.succ_pos _
    unfold exponents at hn ⊢
    unfold W smallWidth
    omega
  have hp := box_estimates P.terms () (fun _ => 0) w i (fun _ => hW)
    (fun _ => le_rfl) (fun x _ u => ⟨Nat.zero_le _,by simpa [w,Cells.terms] using hw x u⟩)
  let T : P.Data := ⟨fun _ => boxWeight w i,fun _ => boxHeight (fun _ => 0) w i,
    fun _ => boxCopies w i,fun _ => boxSlope w i k,fun _ => false,
    fun _ => weight_pos w i,fun x => hp.1 x rfl,
    fun ⟨⟩ => hp.2,fun _ => box_allowed w hik⟩
  refine ⟨P,T,?_⟩
  rw [mass_const_unit _ _ rfl]
  have he : (boxSlope w i k).a = 2 := by
    simp only [boxSlope,boxWeight,Ne.symm hik,ite_false,w,Nat.div_self hW]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  change ((Fintype.card (Keys T.copies)) : ℝ) ≤ _
  have hcard : Fintype.card (Keys T.copies) = boxCopies w i := by
    simp [T,Fintype.card_sigma]
  rw [hcard]
  simp [boxCopies,w,W]

end HilbertQuarter.Mesh
