import Echelon

/-!
# Sparse vector records and dual probes in a pivot chart
-/
noncomputable section
namespace HilbertQuarter.Echelon
open Matrix Plucker Module

variable {I J F K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Field K] [Field F] [Algebra K F] {a : I → ℕ} {p : J → I} {X : Matrix I J F}

def standard (p : J → I) := (Finset.univ.image p)ᶜ

omit [DecidableEq J] in
@[simp] theorem mem_standard (i : I) : i ∈ standard p ↔ i ∉ Set.range p := by
  simp [standard,Set.mem_range]

theorem Ordered.card_standard (h : Ordered a p X) :
    (standard p).card + finrank F (space X) = Fintype.card I := by
  rw [standard,Finset.card_compl,Finset.card_image_of_injective _ h.injective,
    Finset.card_univ,dim h.pivot,Nat.sub_add_cancel (Fintype.card_le_of_injective p h.injective)]

def probe (p : J → I) (X : Matrix I J F) (g : I) : I → F :=
  Pi.single g 1 - ∑ j, X g j • Pi.single (p j) 1

theorem Ordered.annihilates (h : Ordered a p X) (g : I) (v : I → F) (hv : v ∈ space X) :
    probe p X g ⬝ᵥ v = 0 := by
  rw [probe,sub_dotProduct,single_dotProduct,sum_dotProduct,one_mul,sub_eq_zero]
  simp only [smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul]
  exact (congrFun (expand h.pivot hv) g).symm

omit [DecidableEq J] in
theorem probe_eq {g : I} (hg : g ∈ standard p) : probe p X g g = 1 := by
  have hne (j : J) : g ≠ p j := fun he => (mem_standard _).mp hg ⟨j,he.symm⟩
  simp [probe,Finset.sum_apply,hne]

omit [Fintype I] in
theorem Ordered.probe_le (h : Ordered a p X) (g i : I) (hi : probe p X g i ≠ 0) :
    a i ≤ a g := by
  by_contra! hn
  have hg : i ≠ g := fun he => hn.ne (congrArg a he.symm)
  have hz (j : J) : X g j * (Pi.single (p j) 1 : I → F) i = 0 := by
    by_cases he : i = p j
    · rw [show X g j = 0 from by
        by_contra hne
        exact hn.not_ge (he.symm ▸ h.later g j hne),zero_mul]
    · simp [he]
  simp only [probe,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz,
    Finset.sum_const_zero,sub_zero] at hi
  simp [hg] at hi

def high (p : J → I) (G : Finset I) := G \ standard p
def low (p : J → I) (G : Finset I) := G ∩ standard p

variable {G : Finset I}

omit [DecidableEq J] in
theorem pivot_of_high (g : high p G) : ∃ j, p j = g := by
  have hn := (Finset.mem_sdiff.mp g.property).2
  exact not_not.mp fun h => hn ((mem_standard _).mpr h)

def index (g : high p G) := (pivot_of_high g).choose

omit [DecidableEq J] in
theorem index_val (g : high p G) : p (index g) = g :=
  (pivot_of_high g).choose_spec

def relation (p : J → I) (X : Matrix I J F) (G : Finset I) (g : high p G) := X.col (index g)

def functional (p : J → I) (X : Matrix I J F) (G : Finset I) (g : low p G) :=
  probe p X g

def firstData (p : J → I) (X : Matrix I J F) (G : Finset I) (z : high p G × standard p) :=
  relation p X G z.1 z.2

theorem Ordered.relation_mem (h : Ordered a p X) {E : IntermediateField K F}
    (hc : ∀ z, firstData p X G z ∈ E) (g : high p G) (i : I) :
    relation p X G g i ∈ E := by
  by_cases hi : i ∈ standard p
  · exact hc (g,⟨i,hi⟩)
  rw [mem_standard,not_not] at hi
  obtain ⟨j,rfl⟩ := hi
  change X (p j) (index g) ∈ E
  rw [h.pivot_entry]
  split <;> simp

end HilbertQuarter.Echelon
