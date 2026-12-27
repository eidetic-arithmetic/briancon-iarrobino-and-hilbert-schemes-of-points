import Congruence
import ChartDimension

namespace HilbertQuarter.Congruence
open Dimension Monomial Jets Relations Chart Transfer MatrixChart Lower

theorem transfer_chain {X Y : Type} (A : Basis X) (B : Basis Y) (f : X → Y) (g : Y → X)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y)
    (pull : ∀ U, B U → A (fun x => U (f x)))
    (push : ∀ U, A U → B (fun y => U (g y))) {d} (h : chain A d) : chain B d := by
  obtain ⟨C,hC,hS⟩ := h
  refine ⟨fun i y => C i (g y),?_,?_⟩
  · intro i hi
    obtain ⟨hc,⟨x,hx⟩,irr⟩ := hC i hi
    refine ⟨?_,⟨f x,by simpa only [left] using hx⟩,?_⟩
    · intro y hy
      apply hc
      intro U hU hu
      obtain ⟨z,hz,uz⟩ := hy _ (push U hU) hu
      exact ⟨g z,hz,uz⟩
    · rintro U V hu hv ⟨a,ha,ua⟩ ⟨b,hb,vb⟩
      obtain ⟨z,hz,uz,vz⟩ := irr _ _ (pull U hu) (pull V hv)
        ⟨g a,ha,by simpa only [right] using ua⟩ ⟨g b,hb,by simpa only [right] using vb⟩
      exact ⟨f z,by simpa only [left] using hz,uz,vz⟩
  · intro i hi
    obtain ⟨inc,x,hx,hne⟩ := hS i hi
    exact ⟨fun y => inc (g y),f x,by simpa only [left] using hx,by simpa only [left] using hne⟩

variable {m e : Nat} {K : Type} [Lean.Grind.Field K]
def opens (L : Frame m e) (p : Bool) : Basis (Space L K p) :=
  fun U => ∃ a : Form K (Entry L), ∀ R, U R ↔ a.atPt (coords L R) ≠ 0

theorem chains (L : Frame m e) (p : Bool) (d : Nat)
    (un : L.basis.Nodup) (all : ∀ s, s ∈ L.basis) :
    chain (opens (K := K) L p) d ↔ chain (basic (locus (K := K) L p)) d := by
  let f := fun R : Space L K p =>
    (⟨coords L R,(classify L R un all).1⟩ : Subtype (locus L p))
  let g := fun x : Subtype (locus (K := K) L p) =>
    (⟨_,kernel_valid L un all _ x.property⟩ : Space L K p)
  have left (R) : g (f R) = R := Subtype.ext (classify L R un all).2
  have right (x) : f (g x) = x := Subtype.ext (back L un all _ x.property)
  have pull : ∀ U, basic (locus (K := K) L p) U → opens L p (fun R => U (f R)) := by
    rintro U ⟨a,h⟩; exact ⟨a,fun R => h (f R)⟩
  have push : ∀ U, opens (K := K) L p U → basic (locus L p) (fun x => U (g x)) := by
    rintro U ⟨a,h⟩
    refine ⟨a,fun x => ?_⟩
    have eq : coords L (g x) = x.val := congrArg Subtype.val (right x)
    exact (h (g x)).trans (by rw [eq])
  exact ⟨transfer_chain _ _ f g left right pull push,transfer_chain _ _ g f right left push pull⟩

def quotientChain (K : Type) [Lean.Grind.Field K] (m e n d : Nat) (p : Bool) :=
  ∃ L : Frame m e, ordinary L ∧ L.basis.length = n ∧ L.basis.Nodup ∧
    (∀ x, x ∈ L.basis) ∧ chain (opens (K := K) L p) d

theorem quotient_iff {n d p} : quotientChain K m e n d p ↔ hasChain K m e n d p := by
  constructor
  · rintro ⟨L,hs,hl,un,all,h⟩
    exact ⟨L,hs,hl,un,all,(Commuting.chain_iff L p d hs un all).mp
      ((chains L p d un all).mp h)⟩
  · rintro ⟨L,hs,hl,un,all,h⟩
    exact ⟨L,hs,hl,un,all,(chains L p d un all).mpr
      ((Commuting.chain_iff L p d hs un all).mpr h)⟩

theorem lower (u : Nat → K) (hu : Function.Injective u)
    (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    ∃ C, ∀ e n, 0 < e → C*e ≤ n →
      ∃ d, quotientChain K m e n d true ∧ quotientChain K m e n d false ∧
      e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1)*(k+1)^(2*m*(m+1)) := by
  simpa only [quotient_iff] using uniform_lower u hu m hm k

open Squeeze Limits
def dimension (K : Type) [Lean.Grind.Field K] (m e n : Nat) (p : Bool) (d : Nat) :=
  quotientChain K m e n d p ∧ ∀ j, quotientChain K m e n j p → j ≤ d

theorem both (u : Nat → K) (hu : Function.Injective u) (m : Nat) (hm : 2 ≤ m)
    (geom : ChartDimension.upperInput K m) :
    uniform (fun k e n => ∃ a b,
      dimension K m e n true a ∧ dimension K m e n false b ∧ a ≤ b ∧
      R m e n * k^(2*m*(m+1)) ≤ B m * a^(m+1) * (k+1)^(2*m*(m+1)) ∧
      B m * b^(m+1) * k^(m+1) ≤ R m e n * (k+1)^(m+1)) := by
  simpa only [dimension,quotient_iff,ChartDimension.dimension] using
    ChartDimension.both u hu m hm geom
end HilbertQuarter.Congruence
