import SortingPath

/-!
# A single degeneration for the entire family of operators
-/
noncomputable section
namespace HilbertQuarter.Branch
open Polynomial Matrix Plucker Invariant
variable {K U I F : Type} [Field K] [Field F] [Algebra K F] [Fintype U] [Fintype I]
  {w : I → U → ℕ} {σ : I → Slope} {side : I → Bool}

structure Sorting (K : Type) [Field K] (w : I → U → ℕ) (σ : I → Slope) (side : I → Bool) where
  z : U → K
  c : I → K
  f : I → U → K
  g : I → U → K
  sep : Separate σ c
  good : ∀ i, Moments z (w i) (σ i) (side i) (f i) (g i)

theorem sorting (K : Type) [Field K] [Infinite K] [DecidableEq U]
    (hw : ∀ i, Allowed (w i) (σ i) (side i)) : Nonempty (Sorting K w σ side) := by
  let z := fun u => Infinite.natEmbedding K (Fintype.equivFin U u).val
  have hz : Function.Injective z := (Infinite.natEmbedding K).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin U).injective)
  obtain ⟨c,hc⟩ := separate K σ
  choose f g h using fun i => moments hz (hw i)
  exact ⟨⟨z,c,f,g,hc,h⟩⟩

namespace Sorting
variable (D : Sorting K w σ side) (v : I → U → K) (H : I → ℕ)

def form (i : I) (u : U) := raw (w i) (σ i) (side i) (D.c i) (D.f i) (D.g i) (v i) u
def form' (i : I) (j : Dir) :=
  sorted D.z (w i) (σ i) (side i) (D.c i) (D.f i) (D.g i) (v i) j.rank

variable [DecidableEq I]

def source (u : U) := series H (fun i => D.form v i u)
def dest (j : Dir) := series H (fun i => D.form' v i j)

omit [Fintype I] [DecidableEq I] in
theorem relation (i : I) (j : Dir) (k : ℕ) (t : F) :
    t^2 * aeval t ((D.form' v i j).coeff k) =
      t^j.rank * ∑ u, algebraMap K F (D.z u ^ j.rank) * aeval t ((D.form v i u).coeff k) := by
  have he := sorted_eq (v := v i) (c := D.c i) (D.good i) j.rank
  have h := congrArg (fun p : K[X][X] => aeval t (p.coeff k)) he
  simp only [time,blend,scalar,RingHom.comp_apply,← _root_.map_pow,coeff_C_mul,finsetSum_coeff] at h
  simpa [form,form'] using h

omit [Fintype I] in
theorem operators (j : Dir) (t : F) :
    t^2 • atParam (D.dest v H) t j =
      t^j.rank • ∑ u, algebraMap K F (D.z u ^ j.rank) • atParam (D.source v H) t u := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,atParam,Matrix.map_apply]
  by_cases h : a.1 = b.1 ∧ b.2.val ≤ a.2.val
  · simp only [source,dest,series,Matrix.of_apply,h,and_self,↓reduceIte]
    exact D.relation v b.1 j (a.2.val - b.2.val) t
  simp [source,dest,series,h]

theorem kept {t : F} (ht : t ≠ 0) {W : Submodule F (Keys H → F)}
    (hw : Kept (atParam (D.source v H) t) W) : Kept (atParam (D.dest v H) t) W := by
  intro j x hx
  apply (W.smul_mem_iff (pow_ne_zero 2 ht)).mp
  rw [← smul_mulVec,operators,smul_mulVec,sum_mulVec]
  refine W.smul_mem _ (W.sum_mem fun u _ => ?_)
  rw [smul_mulVec]
  exact W.smul_mem _ (hw u x hx)

omit [Fintype I] in
theorem zero (F : Type) [Field F] [Algebra K F] (j : Dir) :
    Invariant.extend (atParam (D.dest v H) (0 : K)) F j =
      series H (fun i => (start (σ i) (side i) (D.c i) j).map (algebraMap K F)) := by
  have he : atParam (D.dest v H) (0 : K) j =
      series H (fun i => start (σ i) (side i) (D.c i) j) := by
    change (D.dest v H j).map (aeval (0 : K)).toRingHom = _
    rw [dest,series_map]
    exact congrArg (series H) (funext fun i => sorted_zero (D.good i) j)
  rw [Invariant.extend,he,series_map]

theorem special : Bound (atParam (D.dest v H) (0 : K)) ↑(total σ side / 2) := by
  apply bound D.sep
  intro F _ _ j x i
  rw [zero]
  cases j with
  | u =>
    have he := series_term_at (p := fun k =>
      (start (σ k) (side k) (D.c k) .u).map (algebraMap K F))
      (i := i) (a := (σ i).d) (c := 1) (by simp [start]) x
    simpa [atString,scaled] using he
  | y =>
    cases e : side i
    · exact series_term_at (a := (σ i).a) (c := algebraMap K F (D.c i))
        (by simp [start,e]) _
    · exact series_zero_at (by simp [start,e]) _
  | x =>
    cases e : side i
    · exact series_zero_at (by simp [start,e]) _
    · exact series_term_at (a := (σ i).a) (c := algebraMap K F (D.c i))
        (by simp [start,e]) _

theorem generic {t : F} (ht : Transcendental K t) {W : Submodule F (Keys H → F)}
    (hw : Kept (atParam (D.source v H) t) W) :
    cost (Parameters.generated K (fun _ : Unit => t)) W ≤ ↑(total σ side / 2) :=
  Bound.generic _ (D.special v H) t ht W (D.kept v H ht.ne_zero hw)

end Sorting
end HilbertQuarter.Branch
