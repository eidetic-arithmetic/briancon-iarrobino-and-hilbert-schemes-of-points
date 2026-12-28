import Records
import Pins

/-!
# Dimension bound from sparse records

One pivot column costs exactly the number of nonpivot rows. One probe
costs the size of a set outside which the recorded relations admit
triangular elimination. The bound on the remaining band is taken with
all interactions between its positions present.
-/
noncomputable section
namespace HilbertQuarter.Echelon
open Matrix Plucker Parameters
open scoped Cardinal
variable {I J F K U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field K] [Field F] [Algebra K F] {a : I → ℕ} {p : J → I} {X : Matrix I J F}
    {W : Submodule F (I → F)} {G R : Finset I}

def Eliminates (a : I → ℕ) (W : Submodule F (I → F)) (E : IntermediateField K F)
    (R : Finset I) : Prop :=
  ∀ i, i ∉ R → ∃ v ∈ W, First a i v ∧ ∀ j, v j ∈ E

theorem complete {E : IntermediateField K F} (ha : Function.Injective a)
    (he : Eliminates a W E R) {f : I → F} (hf : ∀ v ∈ W, f ⬝ᵥ v = 0)
    (hr : ∀ i ∈ R, f i ∈ E) (i : I) : f i ∈ E := by
  classical
  by_contra h
  let B := Finset.univ.filter fun i => f i ∉ E
  obtain ⟨j,hj,hm⟩ := B.exists_max_image a ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hn := (Finset.mem_filter.mp hj).2
  obtain ⟨v,hv,hl,hc⟩ := he j (fun g => hn (hr j g))
  have H : ∑ k ∈ Finset.univ.erase j, f k * v k ∈ E := by
    apply E.toSubalgebra.sum_mem
    intro k hk
    by_cases hy : v k = 0
    · simp [hy]
    refine E.mul_mem ?_ (hc k)
    by_contra hbad
    have hle := hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩)
    exact (Finset.mem_erase.mp hk).1 (ha (hle.antisymm (hl.2 k hy)))
  have hz := hf v hv
  rw [dotProduct,← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hz
  apply hn
  have hl' := E.div_mem (E.neg_mem H) (hc j)
  rwa [← eq_neg_of_add_eq_zero_right hz,mul_div_cancel_right₀ _ hl.1] at hl'

def records (p : J → I) (X : Matrix I J F) (G R : Finset I) :
    (high p G × standard p) ⊕ (low p G × R) → F :=
  Sum.elim (firstData p X G) (fun z => functional p X G z.1 z.2)

theorem Ordered.sparse (h : Ordered a p X) (ha : Function.Injective a)
    (A : U → Matrix I I K) (b : U → ℕ)
    (hA : ∀ u i j, A u i j ≠ 0 → a i = a j + b u)
    (hw : Kept (Invariant.extend A F) (space X))
    (he : ∀ E : IntermediateField K F, (∀ z, firstData p X G z ∈ E) →
      Eliminates a (space X) E R)
    (s : Finset I)
    (force : ∀ (L : Type) [Field L] [Algebra K L] (Y : Submodule L (I → L)),
      Kept (Invariant.extend A L) Y → (∀ g : high p G, Pi.single g.val 1 ∈ Y) →
      (∀ (g : low p G) v, v ∈ Y → v g = 0) → Band.Forced s Y)
    {d : Cardinal} (hb : Invariant.Bound (Band.cut s A) d) :
    cost K (space X) ≤ ↑((high p G).card * (standard p).card +
      (low p G).card * R.card) + d := by
  let x := records p X G R
  let E := generated K x
  have hc (z) : firstData p X G z ∈ E := mem K x (.inl z)
  have hr (g i) : relation p X G g i ∈ E := h.relation_mem hc g i
  have hf (g : low p G) (i) : functional p X G g i ∈ E :=
    complete ha (he E hc) (h.annihilates g) (fun j hj => mem K x (.inr (g,⟨j,hj⟩))) i
  let r : high p G → I → E := fun g i => ⟨_,hr g i⟩
  let f : low p G → I → E := fun g i => ⟨_,hf g i⟩
  have hp : Pins.Data (Invariant.extend A E) a b r f := by
    refine ⟨ha,?_,?_,?_,?_,?_⟩
    · intro u i j hn
      apply hA u i j
      intro heq
      exact hn (by simp [Invariant.extend,heq])
    · intro g
      apply Subtype.ext
      change X g (index g) = 1
      exact (congrArg (fun i => X i (index g)) (index_val g)).symm.trans (h.diag _)
    · intro g i hn
      rw [← index_val g]
      exact h.later i _ (fun heq => hn (Subtype.ext heq))
    · intro g
      exact Subtype.ext (probe_eq (Finset.mem_inter.mp g.property).2)
    · exact fun g i hn => h.probe_le g i (fun heq => hn (Subtype.ext heq))
  have hd : Invariant.Bound (Pins.augment (Invariant.extend A E) r f) d := by
    apply hp.reduce s _ (hb.change E)
    intro L _ _ Y hY hh hl
    let _ : Algebra K L := Algebra.compHom L (algebraMap K E)
    exact force L Y hY hh hl
  refine (tower K (space X) x).trans (add_le_add ?_ ?_)
  · simpa only [Cardinal.mk_fintype,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] using Parameters.bound K x
  · apply hd F
    rw [Pins.extend_augment]
    have hEq : Invariant.extend (Invariant.extend A E) F = Invariant.extend A F := by
      funext u
      ext i j
      exact (IsScalarTower.algebraMap_apply K E F _).symm
    rw [hEq]
    exact Pins.kept hw (fun g => column X (index g)) (fun g => h.annihilates g)

end HilbertQuarter.Echelon
