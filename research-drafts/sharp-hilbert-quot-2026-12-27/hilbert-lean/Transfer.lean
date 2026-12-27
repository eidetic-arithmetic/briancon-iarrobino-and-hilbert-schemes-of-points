import Monomial

namespace HilbertQuarter.Transfer
open Dimension Chart Jets Lower Monomial
variable {K I : Type} [Lean.Grind.Field K]

/-- A chain in any subset of a polynomial coordinate space is a lower
bound on the dimension of the ambient locus. Closures are taken again
in the larger locus to avoid any closed-immersion assumption. -/
theorem enlarge {V W : (I → K) → Prop} (inc : ∀ x, V x → W x) {d : Nat}
    (h : chain (basic V) d) : chain (basic W) d := by
  classical
  obtain ⟨C,hC,step⟩ := h
  let f := fun x : Subtype V => (⟨x.val,inc _ x.property⟩ : Subtype W)
  let D := fun i (y : Subtype W) => ∃ x, C i x ∧ f x = y
  apply by_images _ _ D
  · intro i hi
    obtain ⟨⟨x,hx⟩,irr⟩ := (hC i hi).2
    refine ⟨⟨f x,x,hx,rfl⟩,?_⟩
    rintro U Z ⟨p,hp⟩ ⟨q,hq⟩ ⟨_,⟨a,ha,rfl⟩,ua⟩ ⟨_,⟨b,hb,rfl⟩,zb⟩
    obtain ⟨c,hc,uc,zc⟩ := irr (fun y => U (f y)) (fun y => Z (f y))
      ⟨p, fun y => hp (f y)⟩ ⟨q,fun y => hq (f y)⟩ ⟨a,ha,ua⟩ ⟨b,hb,zb⟩
    exact ⟨_,⟨c,hc,rfl⟩,uc,zc⟩
  · rintro i hi _ ⟨x,hx,rfl⟩
    exact ⟨x,(step i hi).1 x hx,rfl⟩
  · intro i hi
    obtain ⟨x,hx,hn⟩ := (step i hi).2
    have miss : ¬ closure (basic V) (C i) x := fun hc => hn ((hC i (by omega)).1 x hc)
    unfold closure at miss
    simp only [Classical.not_forall] at miss
    obtain ⟨U,⟨p,hp⟩,ux,no⟩ := miss
    refine ⟨fun y => p.atPt y.val ≠ 0,⟨p,fun _ => Iff.rfl⟩,
      ⟨f x,⟨x,hx,rfl⟩,(hp x).mp ux⟩,?_⟩
    rintro ⟨_,⟨z,hz,rfl⟩,uz⟩
    exact no ⟨z,hz,(hp z).mpr uz⟩

/-- Punctual means vanishing on all terms of sufficiently high degree.
In the unrestricted version only the multiplication equations are imposed. -/
def locus {m e : Nat} (L : Layout (Term m e) (Var m)) (punctual : Bool)
    (f : Entry L → K) : Prop :=
  compatible L f ∧ (punctual = true →
    ∃ cap, ∀ x, cap < deg x.1 → ∀ c, nf L f x c = 0)

def chartChain (K : Type) [Lean.Grind.Field K] (m e n d : Nat) (p : Bool) :=
  ∃ L : Layout (Term m e) (Var m),
    L.step = (fun i x => (step i x.1,x.2)) ∧ L.basis.length = n ∧
    L.basis.Nodup ∧ (∀ x, x ∈ L.basis) ∧
    chain (basic (locus (K := K) L p)) d

theorem forget {m e n d} (h : chartChain K m e n d true) :
    chartChain K m e n d false := by
  obtain ⟨L,hs,hl,hu,hf,hc⟩ := h
  exact ⟨L,hs,hl,hu,hf,enlarge (fun _ h => ⟨h.1,by simp⟩) hc⟩

theorem uniform_both (u : Nat → K) (hu : Function.Injective u)
    (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    ∃ C, ∀ e n, 0 < e → C*e ≤ n →
      ∃ d, chartChain K m e n d true ∧ chartChain K m e n d false ∧
      e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1)*(k+1)^(2*m*(m+1)) := by
  obtain ⟨C,hC⟩ := punctual_chains u hu m hm k
  refine ⟨C,?_⟩
  intro e n he hn
  obtain ⟨d,⟨L,kill,cap,hs,hl,un,full,cut,_,hc⟩,bound⟩ := hC e n he hn
  have h : chartChain K m e n d true := by
    refine ⟨L,hs,hl,un,full,enlarge ?_ hc⟩
    intro f hf
    exact ⟨hf.1,fun _ => ⟨cap,fun x hx => hf.2 x (cut x hx)⟩⟩
  exact ⟨d,h,forget h,bound⟩
end HilbertQuarter.Transfer
