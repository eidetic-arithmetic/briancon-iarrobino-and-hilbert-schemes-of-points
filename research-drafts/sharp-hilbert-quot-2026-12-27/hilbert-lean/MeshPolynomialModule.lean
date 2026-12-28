import MeshGraphQuotient
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Generated punctual representations of polynomial module quotients -/

noncomputable section
open scoped Classical BigOperators
namespace HilbertQuarter.Mesh
open ChartPoints CoordinateChart Monomial ChartRing Module MvPolynomial
attribute [local instance] varType

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {m e : ℕ}

/-- Generation guarantees a finite word expression over the representation field. -/
theorem wordRead_surjective (T : Var m → Module.End K M) (v : Fin e → M) (hgen : Generates T v) :
    Function.Surjective (wordRead T v : WordCombination K m e → M) := by
  let W : Submodule K M :=
    { carrier := Set.range (wordRead T v)
      zero_mem' := ⟨[],rfl⟩
      add_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a++b,by simp [wordRead,List.sum_append]⟩
      smul_mem' := by
        rintro c _ ⟨w,rfl⟩
        refine ⟨w.map (fun z => (c*z.1,z.2)),?_⟩
        induction w with
        | nil => simp [wordRead]
        | cons a w ih => simp [wordRead,smul_add,mul_smul] at ih ⊢; exact ih }
  have htop : W = ⊤ := by
    apply hgen
    · intro j
      exact ⟨[(1,j,[])],by simp [wordRead,applyWord]⟩
    · intro i y hy
      obtain ⟨w,rfl⟩ := hy
      refine ⟨w.map (fun z => (z.1,z.2.1,i::z.2.2)),?_⟩
      induction w with
      | nil => simp [wordRead]
      | cons a w ih => simp [wordRead,applyWord] at ih ⊢; exact ih
  intro x
  have hx : x ∈ W := htop.symm ▸ Submodule.mem_top
  exact hx

local notation "R₀" => MvPolynomial (Var m) K
local notation "𝔪₀" => idealOfVars (Var m) K
variable [Module (MvPolynomial (Var m) K) M] [IsScalarTower K (MvPolynomial (Var m) K) M]

/-- The coordinate multiplication endomorphisms in a polynomial module. -/
def moduleCoordinates (K M : Type) [Field K] [AddCommGroup M] [Module K M] (m : ℕ)
    [Module (MvPolynomial (Var m) K) M] [IsScalarTower K (MvPolynomial (Var m) K) M] :
    Var m → Module.End K M := fun i => Module.toModuleEnd K M (X i : MvPolynomial (Var m) K)

theorem moduleCoordinates_commute (i j : Var m) :
    Commute (moduleCoordinates K M m i) (moduleCoordinates K M m j) :=
  (Commute.all (X i : R₀) (X j)).map (Module.toModuleEnd K M)

variable {I : Type}

/-- Present the generators in the enumeration selected for the chart. -/
def moduleGenerators (E : I ≃ Fin e) (q : (I → R₀) →ₗ[R₀] M) (j : Fin e) : M :=
  q (Pi.single (E.symm j) 1)

theorem moduleCoordinates_generates [Fintype I] (E : I ≃ Fin e) (q : (I → R₀) →ₗ[R₀] M)
    (hq : Function.Surjective q) (W : Submodule K M)
    (hw : ∀ j, moduleGenerators E q j ∈ W)
    (hs : ∀ i x, x ∈ W → moduleCoordinates K M m i x ∈ W) : W = ⊤ := by
  have hp (p : R₀) {x : M} (hx : x ∈ W) : p • x ∈ W := by
    induction p using MvPolynomial.induction_on generalizing x with
    | C c => rw [← MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_smul R₀]; exact W.smul_mem c hx
    | add p q hp hq => rw [add_smul]; exact W.add_mem (hp hx) (hq hx)
    | mul_X p i hp => rw [mul_smul]; exact hp (hs i x hx)
  refine top_unique fun x _ => ?_
  obtain ⟨p,rfl⟩ := hq x
  have he : ∑ i, p i • (Pi.single i 1 : I → R₀) = p := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he,map_sum]
  apply W.sum_mem
  intro i _
  rw [map_smul]
  apply hp
  simpa [moduleGenerators] using hw (E i)

private theorem coord_word (x : M) (w : List (Var m)) :
    applyWord (moduleCoordinates K M m) x w = ((w.map (X : Var m → R₀)).prod) • x := by
  induction w with
  | nil => simp [applyWord]
  | cons i w ih => rw [applyWord,List.map_cons,List.prod_cons,mul_smul,ih]; rfl

private theorem coord_prod (w : List (Var m)) :
    (w.map (X : Var m → R₀)).prod ∈ 𝔪₀^w.length := by
  induction w with
  | nil => simp [Ideal.one_eq_top]
  | cons i w ih =>
    rw [List.length_cons,List.map_cons,List.prod_cons,pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i,rfl⟩) ih

/-- An ideal-power annihilator provides the uniform word cutoff. -/
theorem moduleCoordinates_ends (g : Fin e → M) (N : ℕ)
    (hN : ∀ (p : R₀), p ∈ 𝔪₀^N → ∀ x : M, p • x = 0) :
    Ends (moduleCoordinates K M m) g := by
  refine ⟨N,fun j w hw => ?_⟩
  rw [coord_word]
  exact hN _ (Ideal.pow_le_pow_right hw.le (coord_prod w)) _

end HilbertQuarter.Mesh
