import Relations
namespace HilbertQuarter.GeometricLower
open Jets Dimension Standard Chart Lower Relations
variable {K T I : Type} [Lean.Grind.Field K] {m e : Nat}

/-- A chain in the polynomial topology on normal-form coordinates. Every
point is killed above a finite degree and has stable relation kernel.
These data are defined independently of Krull dimension of the Quot scheme. -/
def witness (K : Type) [Lean.Grind.Field K] (G : Grading T I m e) (n dim : Nat) :=
  ∃ (L : Layout T I) (kill : T → Prop) (cap : Nat),
    L.step = G.step ∧ L.basis.length = n ∧ L.basis.Nodup ∧ (∀ x, x ∈ L.basis) ∧
    (∀ x, cap < G.deg x → kill x) ∧
    (∀ f : Entry L → K, bounded L kill f →
      ∀ p : List (K × T), (∀ c, value L f p c = 0) →
        ∀ i c, value L f (shift L i p) c = 0) ∧
    chain (basic (bounded (K := K) L kill)) dim

theorem construct (G : Grading T I m e) (h : Complete G)
    (u : Nat → K) (hu : Function.Injective u) (he : 0 < e)
    (n j : Nat) (hj : 1 ≤ j) (hn : midpoint m e j ≤ n) :
    witness K G n (grass (e*layer m (j-1))) := by
  cases j with
  | zero => omega
  | succ d =>
    obtain ⟨L,step,len,nd,all,hc⟩ := lower_chart G h he d n hn u hu
    have un : L.basis.Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at nd
      exact List.Pairwise.imp (fun h eq => h (congrArg Subtype.val eq)) nd
    refine ⟨L,high G d (n-midpoint m e (d+1)),d+(n-midpoint m e (d+1)),
      step,len,un,all,?_,fun f hf => kernel_stable L f hf.1 un all,hc⟩
    intro x hx
    exact ⟨by omega,.inr hx⟩

theorem uniform_chains (u : Nat → K) (hu : Function.Injective u)
    (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    ∃ C, ∀ e n, 0 < e → C*e ≤ n → ∀ G : Grading T I m e, Complete G →
      ∃ dim, witness K G n dim ∧
      e^2*(fac (m+1)*n)^(2*m)*k^(2*m*(m+1)) ≤
        (4*(fac m)^2*dim)^(m+1)*(k+1)^(2*m*(m+1)) := by
  let j := 2*fac m+k*(m+3)+1
  refine ⟨layer (m+1) (j-1),?_⟩
  intro e n he hn G h
  rw [Nat.mul_comm] at hn
  have hs : midpoint m e j ≤ n := Nat.le_trans (Nat.sub_le _ _) hn
  obtain ⟨i,hi,h0,h1⟩ := last m e n j he (by unfold j; omega) hs
  unfold midpoint at h1
  rw [Nat.add_sub_cancel] at h1
  unfold j at hi
  exact ⟨_,construct G h u hu he n i (by omega) h0,
    half_layer m i e n k _ hm he (by omega) (by omega) (by omega) (Nat.le_refl _)⟩
end HilbertQuarter.GeometricLower
