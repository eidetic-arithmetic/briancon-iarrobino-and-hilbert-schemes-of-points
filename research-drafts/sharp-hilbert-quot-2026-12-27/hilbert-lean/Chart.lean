import Dimension
import Line
namespace HilbertQuarter.Chart
open Dimension Line
variable {K I : Type} [Lean.Grind.Field K]

inductive Form (K I : Type)
| c (a : K)
| x (i : I)
| add (p q : Form K I)
| mul (p q : Form K I)

def Form.atPt : Form K I → (I → K) → K
| .c a, _ => a
| .x i, f => f i
| .add p q, f => p.atPt f + q.atPt f
| .mul p q, f => p.atPt f * q.atPt f

def segment (x y : I → K) (t : K) (i : I) := x i + t*(y i - x i)

def Form.restrict (x y : I → K) : Form K I → Expr K
| .c a => .const a
| .x i => .add (.const (x i)) (.mul .var (.const (y i - x i)))
| .add p q => .add (p.restrict x y) (q.restrict x y)
| .mul p q => .mul (p.restrict x y) (q.restrict x y)

theorem restriction (p : Form K I) (x y : I → K) (t : K) :
    (p.restrict x y).eval t = p.atPt (segment x y t) := by
  induction p <;> simp_all [Form.restrict,Form.atPt,Expr.eval,segment]

def basic (V : (I → K) → Prop) : Basis (Subtype V) :=
  fun U => ∃ p : Form K I, ∀ x, U x ↔ p.atPt x.val ≠ 0

def plane (V : (I → K) → Prop) (inds : Nat → I → Prop) (i : Nat) (x : Subtype V) :=
  ∀ j, ¬ inds i j → x.val j = 0

theorem affine_chain (V : (I → K) → Prop) (u : Nat → K) (hu : Function.Injective u)
    (d : Nat) (inds : Nat → I → Prop)
    (inc : ∀ i, i < d → ∀ j, inds i j → inds (i+1) j)
    (strict : ∀ i, i < d → ∃ j, inds (i+1) j ∧ ¬ inds i j)
    (inside : ∀ i, i ≤ d → ∀ x : I → K, (∀ j, ¬ inds i j → x j = 0) → V x) :
    chain (basic V) d := by
  classical
  apply by_images (basic V) d (plane V inds)
  · intro i hi
    refine ⟨⟨⟨fun _ => 0,inside i hi _ (fun _ _ => rfl)⟩,fun _ _ => rfl⟩,?_⟩
    rintro U W ⟨p,hp⟩ ⟨q,hq⟩ ⟨x,hx,ux⟩ ⟨y,hy,wy⟩
    have a : segment x.val y.val 0 = x.val := by funext j; unfold segment; grind
    have b : segment x.val y.val 1 = y.val := by funext j; unfold segment; grind
    obtain ⟨l,hl⟩ := eventually_ne (p.restrict x.val y.val) u hu 0
      (by rw [restriction,a]; exact (hp x).mp ux)
    obtain ⟨r,hr⟩ := eventually_ne (q.restrict x.val y.val) u hu 1
      (by rw [restriction,b]; exact (hq y).mp wy)
    have hz : ∀ j, ¬ inds i j → segment x.val y.val (u (l+r)) j = 0 := by
      intro j hj
      unfold segment
      rw [hx j hj,hy j hj]
      grind
    refine ⟨⟨_,inside i hi _ hz⟩,hz,(hp _).mpr ?_,(hq _).mpr ?_⟩
    · exact (restriction p x.val y.val (u (l+r))) ▸ hl (l+r) (by omega)
    · exact (restriction q x.val y.val (u (l+r))) ▸ hr (l+r) (by omega)
  · exact fun i hi x hx j hj => hx j (fun h => hj (inc i hi j h))
  · intro i hi
    obtain ⟨j,hj,hnot⟩ := strict i hi
    let z := fun s => if s = j then (1:K) else 0
    have hz : ∀ s, ¬ inds (i+1) s → z s = 0 := by
      intro s h
      exact ite_eq_right (by intro eq; subst s; exact h hj)
    refine ⟨fun x => x.val j ≠ 0,⟨.x j,fun _ => Iff.rfl⟩,
      ⟨⟨z,inside _ hi z hz⟩,hz,?_⟩,?_⟩
    · change z j ≠ 0
      unfold z
      rw [ite_eq_left rfl]
      grind
    · rintro ⟨x,hx,h⟩
      exact h (hx j hnot)
end HilbertQuarter.Chart
