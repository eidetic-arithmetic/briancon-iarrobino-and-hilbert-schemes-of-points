import Coverage

/-!
# Choosing a normalized chart of a generated representation
-/
noncomputable section
namespace HilbertQuarter.CoordinateChart
open ChartPoints Monomial MatrixChart ChartRing PolyModule Module Jets

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {m e n : ℕ} (T : Var m → Module.End F V) (v : Fin e → V)

def Generates : Prop :=
  ∀ W : Submodule F V, (∀ j, v j ∈ W) → (∀ i y, y ∈ W → T i y ∈ W) → W = ⊤

def Ends : Prop :=
  ∃ cap : ℕ, ∀ j w, cap < List.length w → applyWord T (v j) w = 0

theorem choose (hc : ∀ i j, Commute (T i) (T j)) (hg : Generates T v)
    (hd : finrank F V = n) :
    ∃ (L : Frame m e) (_ : Valid L n) (b : Basis (Col L) F V),
      ∀ a : Col L, b a = applyWord T (v a.val.2) (word a.val.1) := by
  classical
  let u (a : Term m e) := read T hc v (term F a)
  have ht : Submodule.span F (Set.range u) = ⊤ := by
    apply hg
    · intro j
      apply Submodule.subset_span
      exact ⟨(run [],j),by simp [u,applyWord]⟩
    · intro i y hy
      suffices le : Submodule.span F (Set.range u) ≤
          (Submodule.span F (Set.range u)).comap (T i) from le hy
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change T i (u a) ∈ Submodule.span F (Set.range u)
      apply Submodule.subset_span
      exact ⟨(Monomial.step i a.1,a.2),by simp only [u,term_step,read_smul,rep_X]⟩
  obtain ⟨s,_,_,hsp,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty F u) (Set.empty_subset Set.univ)
  have hs : ⊤ ≤ Submodule.span F (Set.range (fun a : s => u a.val)) := by
    rw [← ht]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have hv := hsp (show u a ∈ u '' Set.univ from ⟨a,Set.mem_univ a,rfl⟩)
    exact Submodule.span_mono (by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨⟨b,hb⟩,rfl⟩) hv
  let b : Basis s F V := Basis.mk hli hs
  let _ := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite s
  refine ⟨Coverage.frameOf s,Coverage.frameValid s
    ((finrank_eq_card_basis b).symm.trans hd),b,?_⟩
  intro a
  change b a = _
  rw [show b a = u a.val from Basis.mk_apply _ _ a]
  simp only [u,term,read_vector]

theorem normalize (p : Bool) (hc : ∀ i j, Commute (T i) (T j)) (hg : Generates T v)
    (hd : finrank F V = n) (he : p = true → Ends T v) :
    ∃ (L : Frame m e) (h : Valid L n),
      let _ := colType L h
      ∃ (x : Cell L → F) (g : V ≃ₗ[F] Space L F),
        Normal L n p (ops L x) (generators L x) ∧
        (∀ i y, g (T i y) = ops L x i (g y)) ∧ ∀ j, g (v j) = generators L x j := by
  classical
  obtain ⟨L,h,b,hb⟩ := choose T v hc hg hd
  refine ⟨L,h,?_⟩
  let _ := colType L h
  let g := b.equiv (basis L F) (Equiv.refl (Col L))
  let A : Var m → Module.End F (Space L F) := fun i => g.conj (T i)
  let u := g ∘ v
  have ha (i y) : A i (g y) = g (T i y) := by simp [A,LinearEquiv.conj_apply]
  have hw (j w) : applyWord A (u j) w = g (applyWord T (v j) w) := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [applyWord,applyWord,ih,ha]
  refine ⟨encode L A u,g,?_⟩
  rw [ops_encode,generators_encode]
  refine ⟨⟨?_,?_,?_⟩,fun i y => (ha i y).symm,fun _ => rfl⟩
  · intro i j
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,ha,ha,ha,ha]
    exact congrArg g (LinearMap.congr_fun (hc i j).eq y)
  · intro a
    rw [hw,← hb]
    exact b.equiv_apply _ _ _
  · intro hp j w hw'
    have hz := WordFiltration.cutoff T (fun j w => applyWord T (v j) w)
      (fun _ _ _ => rfl) (he hp) j w (hd.trans hw'.symm).le
    rw [hw,hz,map_zero]

end HilbertQuarter.CoordinateChart
