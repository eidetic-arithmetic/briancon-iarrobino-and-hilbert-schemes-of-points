import MeshSplitPoint
import MeshChartJetAlgebra

/-! # Passing from a split punctual summand to the full primary block -/

noncomputable section
open scoped Classical BigOperators

namespace HilbertQuarter.SplitSpecialization
open Jets Monomial ChartRing ChartPoints MatrixChart Matrix MeshSupport Module Box
attribute [local instance] varType

private theorem intertwines_pow_sub {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (R : V →ₗ[F] W) (T : Module.End F V) (A : Module.End F W)
    (h : ∀ a, R (T a) = A (R a)) (c : F) (k : ℕ) (a : V) :
    R (((T-c • 1)^k) a) = ((A-c • 1)^k) (R a) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,map_smul,h,ih]

variable {F : Type} [Field F] [IsAlgClosed F]
  {m e n v : ℕ} (L Q : Frame m e) [Finite (Col L)] [Finite (Col Q)]
  (hQ : Valid Q v) [NeZero v]
  {x : Cell L → F} (hx : Normal L n false (ops L x) (generators L x))
  {D : SplitData L Q F} (hD : IsSplit L Q x D)
  (hy : Normal Q v true (ops Q D.entries) (generators Q D.entries))

local instance {W : Frame m e} [Finite (Col W)] : Fintype (Col W) := Fintype.ofFinite _

include hQ hD hy in
/-- A split punctual summand receives the projected generators of its
actual primary block and is a quotient of that block with the same shifts. -/
theorem primary_retraction :
    ∃ p : Point (ops L x), p.val = D.support ∧ v ≤ finrank F (block (ops L x) p) ∧
      ∃ R : block (ops L x) p →ₗ[F] Space Q F, Function.Surjective R ∧
        (∀ i a, R (shift (ops L x) hx.1 p i a) = ops Q D.entries i (R a)) ∧
        ∀ k, R (projected (ops L x) (generators L x) hx.1 p k) = generators Q D.entries k := by
  let T := ops L x
  let B := ops Q D.entries
  let A (i : Var m) : Module.End F (Space Q F) := B i + D.support i • 1
  let j := D.embed.toLin'
  let R := D.retract.toLin'
  have hA (i : Var m) : (A i).toMatrix' = shiftedMatrix Q D.entries D.support i :=
    toMatrix_shifted Q D.entries D.support i
  have hT (i : Var m) : (T i).toMatrix' = actionMatrix L x i := toMatrix_ops L x i
  have hj (i : Var m) (a : Space Q F) : j (A i a) = T i (j a) := by
    have he := congrArg Matrix.toLin' (hD.embed_ops i)
    rw [← hT,← hA,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix'] at he
    exact LinearMap.congr_fun (he).symm a
  have hR (i : Var m) (a : Space L F) : R (T i a) = A i (R a) := by
    have he := congrArg Matrix.toLin' (hD.retract_ops i)
    rw [← hT,← hA,Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix'] at he
    exact LinearMap.congr_fun (he) a
  have hRj (a : Space Q F) : R (j a) = a := by
    have he := congrArg Matrix.toLin' hD.retract_embed
    rw [Matrix.toLin'_mul,Matrix.toLin'_one] at he
    exact LinearMap.congr_fun he a
  have hji : Function.Injective j := (show Function.LeftInverse R j from hRj).injective
  have hjmem (a : Space Q F) : j a ∈ joint T D.support := by
    rw [joint,Submodule.mem_iInf]
    intro i
    obtain ⟨k,hk⟩ := Box.nilpotent Q hy i
    refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k,?_⟩
    rw [← intertwines_pow_sub j (A i) (T i) (hj i) (D.support i) k a]
    rw [show A i - D.support i • 1 = B i from add_sub_cancel_right _ _,hk,LinearMap.zero_apply,map_zero]
  have hjnt : joint T D.support ≠ ⊥ := by
    have hv : 0 < finrank F (Space Q F) := by
      rw [finrank_pi,col_card Q hQ]
      exact NeZero.pos v
    obtain ⟨a,b,hab⟩ := (Module.finrank_pos_iff.mp hv).exists_pair_ne
    intro he
    have ha := hjmem a
    have hb := hjmem b
    rw [he,Submodule.mem_bot] at ha hb
    exact hab (hji (ha.trans hb.symm))
  let p : Point T := ⟨D.support,hjnt⟩
  let e' : Space Q F →ₗ[F] block T p := j.codRestrict _ hjmem
  let R' : block T p →ₗ[F] Space Q F := R.comp (block T p).subtype
  have hf : Function.Surjective R' := fun a => ⟨e' a,hRj a⟩
  have hrank : v ≤ finrank F (block T p) := by
    have h := LinearMap.finrank_le_finrank_of_surjective hf
    rwa [finrank_pi,col_card Q hQ] at h
  refine ⟨p,rfl,hrank,R',hf,?_,?_⟩
  · intro i a
    change R (T i a.val - p.val i • a.val) = B i (R a.val)
    rw [map_sub,map_smul,hR]
    change (B i (R a.val) + p.val i • R a.val) - p.val i • R a.val = _
    exact add_sub_cancel_right _ _
  · intro k
    let P := j.comp R
    have hP (i : Var m) (a : Space L F) : P (T i a) = T i (P a) := by
      change j (R (T i a)) = T i (j (R a))
      rw [hR,hj]
    have hz (q : Point T) (hq : q ≠ p) (a : block T q) : R a.val = 0 := by
      have hp : P a.val ∈ block T p := hjmem (R a.val)
      have hq' : P a.val ∈ block T q := by
        change P a.val ∈ joint T q.val
        rw [joint,Submodule.mem_iInf]
        intro i
        have ha := a.property
        change a.val ∈ joint T q.val at ha
        rw [joint,Submodule.mem_iInf] at ha
        have hm : a.val ∈ (T i).maxGenEigenspace (q.val i) := ha i
        obtain ⟨s,hs⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hm
        refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨s,?_⟩
        rw [← intertwines_pow_sub P (T i) (T i) (hP i) (q.val i) s a.val,hs,map_zero]
      have hzero : P a.val = 0 := by
        have hi : p.val ≠ q.val := fun h => hq (Subtype.ext h.symm)
        exact (Submodule.disjoint_def.mp (Module.End.disjoint_iInf_maxGenEigenspace T hi)) _ hp hq'
      exact hji (hzero.trans (map_zero j).symm)
    let _ := pointType T hx.1
    let u := generators L x k
    have hu : u = ∑ q : Point T, (split T hx.1 u q : Space L F) := by
      simpa only [LinearEquiv.symm_apply_apply] using split_symm_sum T hx.1 (split T hx.1 u)
    have hRu : R u = generators Q D.entries k := hD.retract_generators k
    change R (split T hx.1 u p : Space L F) = _
    rw [← hRu]
    conv_rhs => rw [hu,map_sum]
    symm
    apply Finset.sum_eq_single p
    · intro q _ hq
      exact hz q hq _
    · simp

private theorem intertwines_polynomial {F V W U : Type} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (R : V →ₗ[F] W) (T : U → Module.End F V) (A : U → Module.End F W)
    (hT : ∀ i j, Commute (T i) (T j)) (hA : ∀ i j, Commute (A i) (A j))
    (h : ∀ i a, R (T i a) = A i (R a)) (f : MvPolynomial U F) (a : V) :
    R ((polynomialAction T hT).val f a) = (polynomialAction A hA).val f (R a) := by
  induction f using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes]
    exact R.map_smul c a
  | add f g hf hg =>
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,
      (polynomialAction T hT).property,(polynomialAction A hA).property,hf,h]

def primaryTail (p : Point (ops L x)) (d : ℕ) : Submodule F (block (ops L x) p) :=
  Submodule.span F {z | ∃ (k : Fin e) (w : List (Var m)), d ≤ w.length ∧
    applyWord (shift (ops L x) hx.1 p) (projected (ops L x) (generators L x) hx.1 p k) w = z}

def primaryPositionJetMap (p : Point (ops L x)) (N : ℕ) (P : Finset (Fin e)) (d : ℕ) :
    (positionTerms (U := Var m) (n := N) P d → F) →ₗ[F]
      (block (ops L x) p ⧸ primaryTail L hx p d) :=
  (primaryTail L hx p d).mkQ.comp
    ((read (shift (ops L x) hx.1 p) (shift_commute (ops L x) hx.1 p)
      (projected (ops L x) (generators L x) hx.1 p) N).comp (Band.includeVec _))

omit [NeZero v] in
private theorem retraction_primaryJet (p : Point (ops L x))
    (R : block (ops L x) p →ₗ[F] Space Q F)
    (hR : ∀ i a, R (shift (ops L x) hx.1 p i a) = ops Q D.entries i (R a))
    (hgen : ∀ k, R (projected (ops L x) (generators L x) hx.1 p k) = generators Q D.entries k)
    (P : Finset (Fin e)) (d : ℕ) :
    ∃ q : (block (ops L x) p ⧸ primaryTail L hx p d) →ₗ[F] ChartJet Q D.entries d,
      q.comp (primaryPositionJetMap L hx p v P d) = chartPositionJetMap Q hy P d := by
  let T := shift (ops L x) hx.1 p
  let gen := projected (ops L x) (generators L x) hx.1 p
  have hword (a : block (ops L x) p) (w : List (Var m)) :
      R (applyWord T a w) = applyWord (ops Q D.entries) (R a) w := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [applyWord,applyWord,hR,ih]
  have ht : primaryTail L hx p d ≤ (chartTail Q D.entries d).comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,w,hw,rfl⟩
    change R (applyWord T (gen k) w) ∈ chartTail Q D.entries d
    rw [hword,hgen]
    exact Submodule.subset_span ⟨k,w,hw,rfl⟩
  let q := (primaryTail L hx p d).mapQ (chartTail Q D.entries d) R ht
  have hread : R.comp (read T (shift_commute (ops L x) hx.1 p) gen v) = punctualRead Q hy := by
    apply (Pi.basisFun F (Idx (Var m) e v)).ext
    intro a
    simp only [Pi.basisFun_apply,LinearMap.comp_apply]
    change R (read T (shift_commute (ops L x) hx.1 p) gen v (Pi.single a 1)) =
      read (ops Q D.entries) hy.1 (generators Q D.entries) v (Pi.single a 1)
    rw [Box.single,Box.single,value,value,intertwines_polynomial R T (ops Q D.entries) _ _ hR,hgen]
  refine ⟨q,?_⟩
  apply LinearMap.ext
  intro a
  change q ((primaryTail L hx p d).mkQ
    (read T (shift_commute (ops L x) hx.1 p) gen v (Band.includeVec _ a))) =
      (chartTail Q D.entries d).mkQ (punctualRead Q hy (Band.includeVec _ a))
  have he := LinearMap.congr_fun hread (Band.includeVec _ a)
  exact congrArg (chartTail Q D.entries d).mkQ he

include hQ hD hy in
/-- The same position coefficients inject into the jets of the entire
primary block. The index cap only needs to accommodate the desired depth. -/
theorem primary_injective (P : Finset (Fin e)) (d : ℕ)
    (hi : Function.Injective (chartPositionJetMap Q hy P d)) :
    ∃ p : Point (ops L x), p.val = D.support ∧ v ≤ finrank F (block (ops L x) p) ∧
      Function.Injective (primaryPositionJetMap L hx p v P d) := by
  obtain ⟨p,hp,hv,R,_,hR,hgen⟩ := primary_retraction L Q hQ hx hD hy
  obtain ⟨q,hq⟩ := retraction_primaryJet L Q hx hy p R hR hgen P d
  refine ⟨p,hp,hv,fun a b hab => hi ?_⟩
  have he := congrArg q hab
  change (q.comp (primaryPositionJetMap L hx p v P d)) a =
    (q.comp (primaryPositionJetMap L hx p v P d)) b at he
  rwa [hq] at he

end HilbertQuarter.SplitSpecialization
