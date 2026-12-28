import QuotFunctor

/-!
# Covering actual finite polynomial quotients

The length is the dimension of the polynomial module quotient over the
base field.  Every such kernel occurs in an affine chart on a basis of
terms of degree strictly below that dimension.  No generic coordinates or
assumption on the cardinality of the field are needed.
-/
noncomputable section
namespace HilbertQuarter.Coverage
open Monomial MatrixChart Jets ChartRing ChartPoints PolyModule QuotFunctor MvPolynomial

variable {m e n : ℕ} {p : Bool} {K : Type*} [Field K]

def QuotPoint (n : ℕ) (p : Bool) (N : Kernel K m e) : Prop :=
  FiniteDimensional K (Target N) ∧ Module.finrank K (Target N) = n ∧
    (p = true → power K m e n ≤ N)

def Short (L : Frame m e) (n : ℕ) : Prop :=
  ∀ a : Col L, deg a.val.1 < n

variable (N : Kernel K m e)

def vectors (j : Fin e) (w : List (Var m)) := projection N (vector K j w)

theorem generate :
    WordFiltration.level (K := K) (vectors N) (fun _ => True) = ⊤ := by
  let W := WordFiltration.level (K := K) (vectors N) (fun _ => True)
  have aux (j : Fin e) (r : Pol K m) (w : List (Var m)) :
      projection N (r • vector K j w) ∈ W := by
    induction r using MvPolynomial.induction_on generalizing w with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq,algebraMap_smul,map_smul]
      exact W.smul_mem a (WordFiltration.atLevel (vectors N) j w trivial)
    | add f g hf hg =>
      rw [add_smul,map_add]
      exact W.add_mem (hf w) (hg w)
    | mul_X r i hr =>
      rw [mul_smul]
      exact hr (i :: w)
  apply top_unique
  intro q _
  obtain ⟨f,rfl⟩ := N.mkQ_surjective q
  have eq : ∑ j, f j • gen K m e j = f := (gen K m e).sum_repr f
  change projection N f ∈ W
  rw [← eq,map_sum]
  exact W.sum_mem fun j _ => aux j (f j) []

theorem short_span [FiniteDimensional K (Target N)] (hd : Module.finrank K (Target N) = n) :
    Submodule.span K ((fun a => projection N (term K a)) '' {a : Term m e | deg a.1 < n}) = ⊤ := by
  let T (i : Var m) : Module.End K (Target N) :=
    Algebra.lsmul K K (Target N) (X i : Pol K m)
  have hs (j i w) : vectors N j (i::w) = T i (vectors N j w) :=
    projection_smul N _ _
  have h := WordFiltration.generate T (vectors N) hs (generate N)
  rw [hd] at h
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨j,w,hw,rfl⟩
  exact ⟨(run w,j),by simpa [deg_run],by simp [vectors]⟩

theorem choose_basis [FiniteDimensional K (Target N)]
    (hd : Module.finrank K (Target N) = n) :
    ∃ S : Set (Term m e), (∀ t ∈ S, deg t.1 < n) ∧
      ∃ b : Module.Basis S K (Target N), ∀ a, b a = projection N (term K a.val) := by
  let v (a : Term m e) := projection N (term K a)
  let S := {a : Term m e | deg a.1 < n}
  obtain ⟨s,hsub,_,hsp,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K v) (Set.empty_subset S)
  have hs : ⊤ ≤ Submodule.span K (Set.range (fun a : s => v a.val)) := by
    rw [← short_span N hd]
    apply (Submodule.span_le.mpr hsp).trans
    apply Submodule.span_mono
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  exact ⟨s,fun _ h => hsub h,Module.Basis.mk hli hs,fun a => Module.Basis.mk_apply _ _ a⟩

def frameOf (s : Set (Term m e)) [Fintype s] : Frame m e where
  step i a := (Monomial.step i a.1,a.2)
  std a := a ∈ s
  basis := (Finset.univ : Finset s).toList

theorem frameValid (s : Set (Term m e)) [Fintype s] (hs : Fintype.card s = n) :
    Valid (frameOf s) n := by
  refine ⟨rfl,?_,Finset.nodup_toList _,?_⟩
  · change (Finset.univ : Finset s).toList.length = n
    rw [Finset.length_toList,Finset.card_univ,hs]
  · intro a
    exact (Finset.mem_toList (s := (Finset.univ : Finset s))).mpr (Finset.mem_univ (α := s) a)

theorem cover (h : QuotPoint n p N) :
    ∃ (L : Frame m e) (v : Valid L n), Short L n ∧
      let _ := colType L v
      InChart L n p N := by
  classical
  let _ := h.1
  obtain ⟨S,hS,b,hb⟩ := choose_basis N h.2.1
  let _ := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite S
  let L := frameOf S
  have v : Valid L n := frameValid S ((Module.finrank_eq_card_basis b).symm.trans h.2.1)
  refine ⟨L,v,fun a => hS a.val a.property,?_,h.2.2⟩
  let _ := colType L v
  let E := (basis L K).equiv b (Equiv.refl S)
  have eq : basisMap L N = E.toLinearMap := by
    apply (basis L K).ext
    intro a
    rw [basisMap_basis,LinearEquiv.coe_coe]
    rw [show E (basis L K a) = b a from Module.Basis.equiv_apply _ _ _ _]
    exact (hb a).symm
  rw [eq]
  exact E.bijective

theorem fromChart {L : Frame m e} [Finite (Col L)] (v : Valid L n)
    (h : InChart L n p N) : QuotPoint n p N := by
  let _ := colType L v
  let b := (basis L K).map (LinearEquiv.ofBijective _ h.1)
  exact ⟨Module.Finite.of_basis b,(Module.finrank_eq_card_basis b).trans (col_card L v),h.2⟩

/-- A field-valued quotient is equivalent to occurring in at least one
normalized chart. Different term bases are allowed to overlap. -/
theorem covered_iff (k : Type) [Field k] [Algebra k K] :
    QuotPoint n p N ↔ ∃ (L : Frame m e) (v : Valid L n), Short L n ∧
      let _ := colType L v
      ∃ x : ChartRing.Ring k L n p →ₐ[k] K, (represents L k K v p x).val = N := by
  constructor
  · intro h
    obtain ⟨L,v,hs,hN⟩ := cover N h
    let _ := colType L v
    obtain ⟨x,hx⟩ := (represents L k K v p).surjective ⟨N,hN⟩
    exact ⟨L,v,hs,x,congrArg Subtype.val hx⟩
  · rintro ⟨L,v,_,x,rfl⟩
    let _ := colType L v
    exact fromChart _ v (represents L k K v p x).property

end HilbertQuarter.Coverage
