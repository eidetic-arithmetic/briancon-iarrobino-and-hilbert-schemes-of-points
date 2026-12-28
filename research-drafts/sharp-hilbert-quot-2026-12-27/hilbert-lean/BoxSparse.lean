import Sparse
import BoxOrder

/-!
# Sparse reduction for monomial boxes

Any grid of tests is allowed. The outer approximation consists of terms
whose tested divisors are all standard. Deleting the divisors of tested
standard terms gives the band. Each test is made on the whole module.
-/
noncomputable section
namespace HilbertQuarter.Box
open Echelon Plucker Matrix
open scoped Classical
variable {U K F J : Type} [Field K] [Field F] [Algebra K F] [Fintype U] [DecidableEq U]
    [Fintype J] [DecidableEq J] {e n : ℕ}
    {w : U → ℕ} {c : Fin e → ℕ}

def outer (O G : Finset (Idx U e n)) :=
  Finset.univ.filter fun b => ∀ g ∈ G, Below g b → g ∈ O

def band (O G : Finset (Idx U e n)) :=
  (outer O G).filter fun b => ∀ g ∈ G, Below b g → g ∉ O

def Down (O : Finset (Idx U e n)) :=
  ∀ ⦃x y⦄, Below x y → y ∈ O → x ∈ O

theorem down_outer (O G : Finset (Idx U e n)) : Down (outer O G) := by
  intro x y h hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun g hg he =>
    (Finset.mem_filter.mp hy).2 g hg (he.trans h)⟩

theorem convex (O G : Finset (Idx U e n)) {x y z : Idx U e n}
    (hxy : Below x y) (hyz : Below y z) (hx : x ∈ band O G) (hz : z ∈ band O G) :
    y ∈ band O G :=
  Finset.mem_filter.mpr ⟨down_outer O G hyz (Finset.mem_filter.mp hz).1,
    fun g hg he => (Finset.mem_filter.mp hx).2 g hg (hxy.trans he)⟩

theorem forced (ha : Function.Injective (weight (n := n) w c))
    (O G : Finset (Idx U e n)) (Y : Submodule F (Idx U e n → F))
    (hy : Kept (nil F U e n) Y)
    (hh : ∀ g : ↥(G \ O), Pi.single g.val 1 ∈ Y)
    (hl : ∀ (g : ↥(G ∩ O)) v, v ∈ Y → v g = 0) :
    Band.Forced (band O G) Y := by
  intro b hb
  by_cases ho : b ∈ outer O G
  · have hn : ¬∀ g ∈ G, Below b g → g ∉ O := fun h => hb (Finset.mem_filter.mpr ⟨ho,h⟩)
    push Not at hn
    obtain ⟨g,hg,he,hO⟩ := hn
    have H : ∀ y, Below b y → ∀ v ∈ Y, ∃ z ∈ Y, (z : Idx U e n → F) y = v b := by
      intro y h
      apply climb h
      · exact fun v hv => ⟨v,hv,rfl⟩
      · intro i j hij ih v hv
        obtain ⟨z,hz,eq⟩ := ih v hv
        exact ⟨_,hy j z hz,(up_read ha i j hij z).trans eq⟩
    right
    intro v hv
    obtain ⟨z,hz,eq⟩ := H g he v hv
    exact eq.symm.trans (hl ⟨g,Finset.mem_inter.mpr ⟨hg,hO⟩⟩ z hz)
  · have hn : ¬∀ g ∈ G, Below g b → g ∈ O := fun h =>
      ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    push Not at hn
    obtain ⟨g,hg,he,hO⟩ := hn
    left
    apply climb he (hh ⟨g,Finset.mem_sdiff.mpr ⟨hg,hO⟩⟩)
    intro i j hij ih
    rw [← up_move i j hij]
    exact hy j _ ih

theorem keeps_field (E : IntermediateField K F) {v : Idx U e n → F}
    (hv : ∀ k, v k ∈ E) (i : U) (b : Idx U e n) : action F U e n i v b ∈ E := by
  rw [action,← nil_extend E F U e n,mulVecLin_apply,mulVec,dotProduct]
  exact E.toSubalgebra.sum_mem fun k _ => E.mul_mem ((nil E U e n i b k).property) (hv k)

variable {p : J → Idx U e n} {X : Matrix (Idx U e n) J F}

theorem down (ha : Function.Injective (weight (n := n) w c))
    (h : Ordered (weight w c) p X) (hw : Kept (nil F U e n) (space X)) :
    Down (standard p) := by
  intro x y he hy
  by_contra hn
  rw [mem_standard,not_not] at hn
  obtain ⟨j,rfl⟩ := hn
  have hv : ∃ v ∈ space X, First (weight w c) y v := by
    apply climb he
    · exact ⟨X.col j,Plucker.column X j,h.leads j⟩
    · rintro b i hb ⟨v,hv,hf⟩
      exact ⟨_,hw i v hv,up_first ha i hb hf⟩
  obtain ⟨v,hv,hf⟩ := hv
  exact (mem_standard _).mp hy (h.is_pivot ha hv hf)

theorem eliminate (ha : Function.Injective (weight (n := n) w c))
    (h : Ordered (weight w c) p X) (hw : Kept (nil F U e n) (space X))
    (G : Finset (Idx U e n)) (E : IntermediateField K F)
    (hc : ∀ z, firstData p X G z ∈ E) :
    Eliminates (weight w c) (space X) E (outer (standard p) G) := by
  intro b hb
  have hn : ¬∀ g ∈ G, Below g b → g ∈ standard p :=
    fun he => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  push Not at hn
  obtain ⟨g,hg,he,hO⟩ := hn
  let z : high p G := ⟨g,Finset.mem_sdiff.mpr ⟨hg,hO⟩⟩
  apply climb he
  · have hp : p (index z) = g := index_val z
    exact ⟨relation p X G z,Plucker.column X _,hp ▸ h.leads (index z),h.relation_mem hc z⟩
  · rintro i j hij ⟨v,hv,hf,hm⟩
    exact ⟨_,hw j v hv,up_first ha j hij hf,keeps_field E hm j⟩

theorem sparse (K : Type) [Field K] [Algebra K F]
    (ha : Function.Injective (weight (n := n) w c))
    (h : Ordered (weight w c) p X) (hw : Kept (nil F U e n) (space X))
    (G : Finset (Idx U e n)) {d : Cardinal}
    (hb : Invariant.Bound (Band.cut (band (standard p) G) (nil K U e n)) d) :
    cost K (space X) ≤ ↑((high p G).card * (standard p).card +
      (low p G).card * (outer (standard p) G).card) + d := by
  apply h.sparse ha (nil K U e n) w (homogeneous w c)
    (by rw [nil_extend]; exact hw) (eliminate ha h hw G) _ _ hb
  intro L _ _ Y hy hh hl
  rw [nil_extend] at hy
  exact forced ha (standard p) G Y hy hh hl

end HilbertQuarter.Box
