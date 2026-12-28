import MeshBookkeeping

/-!
# Realizing the exterior charge for an actual monomial band
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Box Sample Branch
open scoped Classical
variable {U : Type} [Fintype U] [DecidableEq U] {e n : ℕ}

theorem topTwo (f : U → ℕ) (hr : 2 ≤ Fintype.card U) :
    ∃ j k : U, j ≠ k ∧ f k ≤ f j ∧ ∀ i, i ≠ j → f i ≤ f k := by
  have h : (univ : Finset U).Nonempty := card_pos.mp (by simp; omega)
  obtain ⟨j,_,hj⟩ := exists_max_image univ f h
  obtain ⟨k,hk'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card U) j
  have he : (univ.erase j : Finset U).Nonempty := ⟨k,mem_erase.mpr ⟨hk',mem_univ k⟩⟩
  obtain ⟨l,hl,hk⟩ := exists_max_image _ f he
  exact ⟨j,l,(mem_erase.mp hl).1.symm,hj l (mem_univ l),fun i hi => hk i (mem_erase.mpr ⟨hi,mem_univ i⟩)⟩

variable {J : Type} [Fintype J] [DecidableEq J] {s : Finset (Idx U e n)}
  {j : Fin e} {b T : ℕ}
  (hs : ∀ x ∈ s, x.1 = j) (P : Cells J (inside s b T)) (C : P.Data)

abbrev Levels (U : Type) (n : ℕ) := U → Fin (n+1)

def exteriorLabels (s : Finset (Idx U e n)) (b T : ℕ) : Finset (Levels U n) :=
  (s.filter fun x => ¬central b T x).image level

variable (u v : Levels U n → U)
variable (hNe : ∀ l, u l ≠ v l) (hMax : ∀ (l : Levels U n) (i : U), (l i).val ≤ (l (u l)).val)

def outerWidth (l : Levels U n) (i : U) := dyadicWidth (l i).val

def paddedCopies (l : Levels U n) :=
  if l ∈ exteriorLabels s b T then boxCopies (outerWidth l) (u l) else 0

omit [DecidableEq U] [Fintype J] [DecidableEq J] in
theorem outer_facts {l : Levels U n} {x : s}
    (h : (withExterior j hs b T P).owner x = .inr l) :
    ¬central b T x.val ∧ level x.val = l ∧ l ∈ exteriorLabels s b T := by
  change (if h : central b T x.val then Sum.inl (P.owner (inner x h)) else
    Sum.inr (level x.val)) = Sum.inr l at h
  split at h
  · contradiction
  · rename_i hn
    obtain rfl := Sum.inr.inj h
    exact ⟨hn,rfl,mem_image_of_mem _ (mem_filter.mpr ⟨x.property,hn⟩)⟩

omit [DecidableEq U] [Fintype J] [DecidableEq J] in
theorem inner_facts {l : J} {x : s}
    (h : (withExterior j hs b T P).owner x = .inl l) :
    ∃ he : central b T x.val, P.owner (inner x he) = l := by
  change (if h : central b T x.val then Sum.inl (P.owner (inner x h)) else
    Sum.inr (level x.val)) = Sum.inl l at h
  split at h
  · exact ⟨_,Sum.inl.inj h⟩
  · contradiction


def extendData : (withExterior j hs b T P).Data := by
  let Q := withExterior j hs b T P
  let w := fun l : Levels U n => boxWeight (outerWidth l) (u l)
  let m := paddedCopies (s := s) (b := b) (T := T) u
  let origin := fun (l : Levels U n) i => outerWidth l i - 1
  let H' := fun l : Levels U n => boxHeight (origin l) (outerWidth l) (u l)
  have hpiece (l) := box_estimates Q.terms (.inr l) (origin l) (outerWidth l) (u l)
    (fun _ => by unfold outerWidth dyadicWidth; positivity)
    (fun i => (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (hMax l i))
    (fun x hx i => by
      have he := (outer_facts hs P hx).2.1
      have hi := congrArg (fun (a : Levels U n) => dyadicWidth (a i).val) he
      change outerWidth l i-1 ≤ exponents x.val i ∧
        exponents x.val i < outerWidth l i-1 + outerWidth l i
      unfold outerWidth
      rw [← hi]
      exact dyadic_mem (exponents x.val i))
  refine ⟨Sum.elim C.weights w,Sum.elim C.height H',Sum.elim C.copies m,
    mergeSlope C.slopes (fun x => boxSlope (outerWidth x.1) (u x.1) (v x.1)),
    mergeSide C.side (fun _ => false),?_,?_,?_,?_⟩
  · rintro (l|l) i
    · exact C.positive l i
    · exact weight_pos _ _ _
  · intro x
    rcases h : Q.owner x with l|l
    · obtain ⟨he,hl⟩ := inner_facts hs P h
      have hv := C.fits (inner x he)
      unfold deg Cells.terms at hv ⊢
      rw [h]
      change dot (C.weights l) (exponents x.val) < C.height l
      exact hl ▸ hv
    · have he := (hpiece l).1 x h
      unfold deg Cells.terms
      rw [h]
      exact he
  · rintro (l|l) k hk E hE
    · apply C.enough l k hk E
      intro y hy
      obtain ⟨⟨x,hx,Hx⟩,hd⟩ := hE y hy
      obtain ⟨he,hh⟩ := inner_facts hs P hx
      exact ⟨⟨inner x he,hh,Hx⟩,hd⟩
    · change k < H' l at hk
      by_cases hl : l ∈ exteriorLabels s b T
      · change E.card ≤ m l
        dsimp only [m,paddedCopies]
        rw [ite_eq_left hl]
        exact (hpiece l).2 k hk E hE
      · have he : E = ∅ := by
          by_contra hn
          obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hn
          obtain ⟨⟨x,hx,_⟩,_⟩ := hE z hz
          exact hl (outer_facts hs P hx).2.2
        simp [he]
  · rintro ⟨l|l,i⟩
    · exact C.allowed ⟨l,i⟩
    · exact box_allowed _ (hNe l)


theorem outer_block_cost (l : Levels U n) :
    mass (fun _ : Fin (paddedCopies (s := s) (b := b) (T := T) u l) =>
      boxSlope (outerWidth l) (u l) (v l)) (fun _ => false) univ =
      if l ∈ exteriorLabels s b T then rectanglePrice (outerWidth l) (u l) (v l) else 0 := by
  rw [mass_const_unit _ _ rfl,card_univ,Fintype.card_fin]
  unfold paddedCopies rectanglePrice
  by_cases h : l ∈ exteriorLabels s b T <;> simp [h]

theorem extend_cost :
    let D := extendData hs P C u v hNe hMax
    mass D.slopes D.side univ ≤ mass C.slopes C.side univ +
      ∑ l ∈ exteriorLabels s b T, rectanglePrice (outerWidth l) (u l) (v l) := by
  intro D
  refine (merge_mass C.slopes
    (fun x : Keys (paddedCopies (s := s) (b := b) (T := T) u) =>
      boxSlope (outerWidth x.1) (u x.1) (v x.1)) C.side (fun _ => false)).trans_eq ?_
  simp_rw [outer_block_cost u v]
  congr 1
  rw [← sum_filter]
  exact sum_congr (by ext l; simp only [mem_filter,mem_univ,true_and]) (fun _ _ => rfl)

theorem add_exterior {D : ℕ} [NeZero D] {O : Finset (Idx U e n)}
    (ho : Down O) (hr : 3 ≤ Fintype.card U)
    (P : Cells J (inside (Fib (band O (grid D O)) j) b T)) (Pdata : P.Data)
    {R : ℕ}
    (hvol : size O j * (2^D)^Fintype.card U ≤ 2^(Fintype.card U*b+R)) :
    ∃ (Q : Cells (J ⊕ Levels U n) (Fib (band O (grid D O)) j)) (Qdata : Q.Data),
      mass Qdata.slopes Qdata.side univ ≤ mass Pdata.slopes Pdata.side univ +
      ((rectangleFactor (Fintype.card U) * Real.sqrt 2) *
        (2:ℝ)^(((Fintype.card U : ℝ)-1)*b+2*(R:ℝ))) *
      ((tailRatio U)^T*(2*(1-tailRatio U)⁻¹)^(Fintype.card U)) := by
  choose u v h using fun l : Levels U n => topTwo (fun i => (l i).val) (by omega : 2 ≤ Fintype.card U)
  have hn (l) : u l ≠ v l := (h l).1
  have hx (l : Levels U n) (i : U) : (l i).val ≤ (l (u l)).val := by
    by_cases he : i = u l
    · simp [he]
    · exact ((h l).2.2 _ he).trans (h l).2.1
  let hs (x) (hx : x ∈ Fib (band O (grid D O)) j) := (mem_filter.mp hx).2
  refine ⟨withExterior j hs b T P,extendData hs P Pdata u v hn hx,?_⟩
  apply (extend_cost hs P Pdata u v hn hx).trans
  apply add_le_add_right
  apply exterior_boxes u v hr (fun l _ => (h l).2.1) (fun l _ => (h l).2.2)
  · intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨hs',_⟩ := mem_filter.mp hx
    have he := dyadic_volume D ho (mem_filter.mp hs').1 b R
      ((mem_filter.mp hs').2.symm ▸ hvol)
    exact he
  · intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    have hn := (mem_filter.mp hx).2
    unfold central at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i, trim_displacement hi⟩

end HilbertQuarter.Mesh
