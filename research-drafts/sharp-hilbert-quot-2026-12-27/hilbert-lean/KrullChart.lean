import Chart
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Polynomial charts and affine Krull dimension

The polynomial expression syntax in Chart has exactly the same basic opens
as multivariate polynomials. A strict chain in an equation locus over an
algebraically closed field is equivalent to a chain of primes in its
coordinate ring. In the forward direction neither algebraic closure nor
finiteness of the variable set is needed. In particular, the equations
need not generate a radical ideal.
-/

noncomputable section

namespace HilbertQuarter.KrullChart
open MvPolynomial Dimension Chart

variable {K I : Type} [Field K]

def poly : Form K I → MvPolynomial I K
  | .c c => C c
  | .x i => X i
  | .add p q => poly p + poly q
  | .mul p q => poly p * poly q

@[simp] theorem eval_poly (x : I → K) (p : Form K I) :
    aeval x (poly p) = p.atPt x := by
  induction p <;> simp_all [poly, Form.atPt]

theorem poly_surjective : Function.Surjective (poly (I := I) (K := K)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.c a, rfl⟩
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨.add u v, rfl⟩
  | mul_X p i hp =>
    obtain ⟨u, rfl⟩ := hp
    exact ⟨.mul u (.x i), rfl⟩

variable {V : (I → K) → Prop}

private def idealOf (S : Subtype V → Prop) :=
  vanishingIdeal K (Subtype.val '' {x | S x})

private theorem mem_idealOf (S : Subtype V → Prop) (p : MvPolynomial I K) :
    p ∈ idealOf S ↔ ∀ x : Subtype V, S x → aeval x.val p = 0 := by
  simp [idealOf]

private theorem basic_poly (V : (I → K) → Prop) (p : MvPolynomial I K) :
    basic V (fun x => aeval x.val p ≠ 0) := by
  obtain ⟨f, rfl⟩ := poly_surjective p
  exact ⟨f, fun x => by simp⟩

private theorem prime {S : Subtype V → Prop} (h : irreducible (basic V) S) :
    (idealOf S).IsPrime := by
  obtain ⟨⟨z,hz⟩, irr⟩ := h
  constructor
  · intro e
    have h1 : (1 : MvPolynomial I K) ∈ idealOf S := e.symm ▸ Submodule.mem_top
    simpa using (mem_idealOf S _).mp h1 z hz
  · intro p q hpq
    rw [mem_idealOf, mem_idealOf]
    by_contra! hn
    obtain ⟨⟨x,hx,px⟩,⟨y,hy,qy⟩⟩ := hn
    obtain ⟨w,hw,pw,qw⟩ := irr _ _ (basic_poly V p) (basic_poly V q)
      ⟨x,hx,px⟩ ⟨y,hy,qy⟩
    have h0 := (mem_idealOf S _).mp hpq w hw
    rw [map_mul] at h0
    exact mul_ne_zero pw qw h0

private theorem strict {S T : Subtype V → Prop} (hc : closed (basic V) S)
    (h : (∀ x, S x → T x) ∧ ∃ x, T x ∧ ¬ S x) :
    idealOf T < idealOf S := by
  refine lt_of_le_not_ge (fun p hp => (mem_idealOf S _).mpr
    fun x hx => (mem_idealOf T _).mp hp x (h.1 x hx)) ?_
  intro le
  obtain ⟨x,hx,hn⟩ := h.2
  apply hn
  apply hc
  rintro U ⟨f,hf⟩ ux
  by_contra hno
  have hp : poly f ∈ idealOf S := (mem_idealOf S _).mpr (by
    intro y hy
    rw [eval_poly]
    exact not_ne_iff.mp fun h' => hno ⟨y,hy,(hf _).mpr h'⟩)
  exact (hf _).mp ux ((eval_poly _ _).symm.trans ((mem_idealOf T _).mp (le hp) x hx))

theorem lower {J : Ideal (MvPolynomial I K)}
    (inV : ∀ x, V x → x ∈ zeroLocus K J) {d : ℕ}
    (h : chain (basic V) d) : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial I K ⧸ J) := by
  rw [ringKrullDim_quotient, Order.le_krullDim_iff]
  obtain ⟨S,hS,step⟩ := h
  let P (i : Fin (d+1)) : PrimeSpectrum.zeroLocus (R := MvPolynomial I K) J :=
    ⟨⟨idealOf (S (d-i.val)), prime (hS _ (Nat.sub_le d i.val)).2⟩,
      fun p hp => (mem_idealOf _ _).mpr fun x _ => inV _ x.property p hp⟩
  refine ⟨⟨d,P,?_⟩, rfl⟩
  intro i
  change idealOf (S (d-i.val)) < idealOf (S (d-(i.val+1)))
  have hi : d-(i.val+1) < d := by omega
  have H := strict (hS _ hi.le).1 (step _ hi)
  rwa [show d-(i.val+1)+1 = d-i.val by omega] at H

variable [IsAlgClosed K] [Finite I]

private theorem prime_meets (P : Ideal (MvPolynomial I K)) [P.IsPrime]
    {p : MvPolynomial I K} (hp : p ∉ P) :
    ∃ x ∈ zeroLocus K P, aeval x p ≠ 0 := by
  by_contra! h
  have hmem : p ∈ vanishingIdeal K (zeroLocus K P) := h
  exact hp (by simpa using hmem)

private theorem prime_irred (P : Ideal (MvPolynomial I K)) [hP : P.IsPrime]
    (inc : ∀ x ∈ zeroLocus K P, V x) :
    irreducible (basic V) (fun x => x.val ∈ zeroLocus K P) := by
  constructor
  · obtain ⟨x,hx,_⟩ := prime_meets P (p := 1) hP.one_notMem
    exact ⟨⟨x,inc x hx⟩,hx⟩
  rintro U W ⟨f,hf⟩ ⟨g,hg⟩ ⟨x,hx,ux⟩ ⟨y,hy,wy⟩
  have hn : poly f * poly g ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h|h
    · exact (hf _).mp ux (by simpa using hx _ h)
    · exact (hg _).mp wy (by simpa using hy _ h)
  obtain ⟨z,hz,nz⟩ := prime_meets P hn
  rw [map_mul, eval_poly, eval_poly] at nz
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  exact ⟨⟨z,inc z hz⟩,hz,(hf _).mpr a,(hg _).mpr b⟩

private theorem strict_zero {P Q : Ideal (MvPolynomial I K)} [P.IsPrime] [Q.IsPrime]
    (h : P < Q) : zeroLocus K Q ⊂ zeroLocus K P := by
  refine ⟨zeroLocus_anti_mono h.le, fun rev => h.not_ge ?_⟩
  simpa using (vanishingIdeal_anti_mono (k := K) rev)

theorem upper {J : Ideal (MvPolynomial I K)} (cover : ∀ x ∈ zeroLocus K J, V x)
    {d : ℕ} (h : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial I K ⧸ J)) :
    chain (basic V) d := by
  rw [ringKrullDim_quotient, Order.le_krullDim_iff] at h
  obtain ⟨p,rfl⟩ := h
  let Q (i : ℕ) := p.toFun ⟨p.length-i, by omega⟩
  let P (i : ℕ) := (Q i).val.asIdeal
  have pr (i : ℕ) : (P i).IsPrime := (Q i).val.isPrime
  have inc (i : ℕ) (x) (hx : x ∈ zeroLocus K (P i)) : V x :=
    cover x (zeroLocus_anti_mono (I := J) (J := P i) (Q i).property hx)
  apply by_images _ _ (fun i x => x.val ∈ zeroLocus K (P i))
  · exact fun i _ => prime_irred (P i) (inc i)
  · intro i hi x hx
    have hlt : P (i+1) < P i := p.strictMono (show
      (⟨p.length-(i+1),by omega⟩ : Fin (p.length+1)) < ⟨p.length-i,by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
    exact zeroLocus_anti_mono hlt.le hx
  · intro i hi
    have hlt : P (i+1) < P i := p.strictMono (show
      (⟨p.length-(i+1),by omega⟩ : Fin (p.length+1)) < ⟨p.length-i,by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨x,hx,hmiss⟩ := Set.exists_of_ssubset (strict_zero hlt)
    obtain ⟨f,hf,hfx⟩ := Set.not_subset.mp
      (show ¬ (↑(P i) : Set (MvPolynomial I K)) ⊆ {q | aeval x q = 0} from hmiss)
    refine ⟨_, basic_poly V f, ⟨⟨x,inc _ _ hx⟩,hx,hfx⟩, ?_⟩
    rintro ⟨y,hy,hyf⟩
    exact hyf (hy f hf)

theorem chain_iff {J : Ideal (MvPolynomial I K)}
    (h : ∀ x, V x ↔ x ∈ zeroLocus K J) (d : ℕ) :
    chain (basic V) d ↔ (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial I K ⧸ J) :=
  ⟨lower (fun x => (h x).mp), upper (fun x => (h x).mpr)⟩

end HilbertQuarter.KrullChart
