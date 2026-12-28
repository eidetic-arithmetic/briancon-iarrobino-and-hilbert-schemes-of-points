import Commuting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Word filtrations on a finite dimensional representation

For a generating frame the words of length strictly less than the dimension
span. If sufficiently long words vanish, words of length equal to the
dimension vanish. Neither statement requires commutation.
-/

noncomputable section
namespace HilbertQuarter.WordFiltration

variable {K U G V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (T : U → V →ₗ[K] V) (v : G → List U → V)
  (step : ∀ j i w, v j (i :: w) = T i (v j w))

def level (v : G → List U → V) (p : ℕ → Prop) : Submodule K V :=
  Submodule.span K {z | ∃ j w, p w.length ∧ v j w = z}

theorem atLevel {p : ℕ → Prop} (j) (w) (h : p w.length) :
    v j w ∈ level (K := K) v p := Submodule.subset_span ⟨j,w,h,rfl⟩

theorem mono {p q : ℕ → Prop} (h : ∀ a, p a → q a) :
    level (K := K) v p ≤ level v q := by
  apply Submodule.span_mono
  rintro _ ⟨j,w,hp,rfl⟩
  exact ⟨j,w,h _ hp,rfl⟩

include step in
theorem act {p q : ℕ → Prop} (h : ∀ a, p a → q (a+1))
    (i : U) {z} (hz : z ∈ level (K := K) v p) :
    T i z ∈ level (K := K) v q := by
  suffices level v p ≤ (level v q).comap (T i) from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨j,w,hp,rfl⟩
  change T i (v j w) ∈ level v q
  rw [← step]
  exact atLevel v j _ (h _ hp)

def tail (n : ℕ) : Submodule K V := level v (n ≤ ·)
def initial (n : ℕ) : Submodule K V := level v (· < n)

include step in
theorem stable_tail {n : ℕ} (h : tail (K := K) v n ≤ tail v (n+1)) :
    tail (K := K) v (n+1) ≤ tail v (n+2) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,_|⟨i,w⟩,hw,rfl⟩
  · simp at hw
  rw [step]
  apply act T v step (p := (n+1 ≤ ·)) (q := (n+2 ≤ ·)) (fun _ _ => by omega)
  exact h (atLevel v j w (by simp at hw; omega))

include step in
theorem stable_initial {n : ℕ} (h : initial (K := K) v (n+1) ≤ initial v n) :
    initial (K := K) v (n+2) ≤ initial v (n+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,_|⟨i,w⟩,hw,rfl⟩
  · exact atLevel v j [] (by simp)
  rw [step]
  apply act T v step (p := (· < n)) (q := (· < n+1)) (fun _ _ => by omega)
  exact h (atLevel v j w (by simp at hw; omega))

include step in
theorem tail_fixed {n : ℕ} (h : tail (K := K) v n ≤ tail v (n+1)) :
    ∀ i, n ≤ i → tail (K := K) v n ≤ tail v i ∧ tail (K := K) v i ≤ tail v (i+1) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨le_rfl,h⟩
  | succ i _ ih => exact ⟨ih.1.trans ih.2,stable_tail T v step ih.2⟩

include step in
theorem initial_fixed {n : ℕ} (h : initial (K := K) v (n+1) ≤ initial v n) :
    ∀ i, n ≤ i → initial (K := K) v i ≤ initial v n ∧
      initial (K := K) v (i+1) ≤ initial v i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨le_rfl,h⟩
  | succ i _ ih => exact ⟨ih.2.trans ih.1,stable_initial T v step ih.2⟩

variable [FiniteDimensional K V]

include step in
theorem cutoff (hend : ∃ cap : ℕ, ∀ j w, cap < w.length → v j w = 0) :
    ∀ j w, Module.finrank K V ≤ w.length → v j w = 0 := by
  obtain ⟨cap,hcap⟩ := hend
  have bound (n : ℕ) (hne : tail (K := K) v n ≠ ⊥) :
      Module.finrank K (tail (K := K) v n) + n ≤ Module.finrank K V := by
    induction n with
    | zero => exact (tail (K := K) v 0).finrank_le
    | succ n ih =>
      have lt : tail (K := K) v (n+1) < tail v n := by
        refine lt_of_le_not_ge (mono v (fun _ _ => by omega)) ?_
        intro h
        apply hne
        have hb : tail (K := K) v (n+cap+1) = ⊥ := by
          apply Submodule.span_eq_bot.mpr
          rintro _ ⟨j,w,hw,rfl⟩
          exact hcap j w (by omega)
        have hle := (tail_fixed T v step (stable_tail T v step h)
          (n+cap+1) (by omega)).1
        exact bot_unique (hb ▸ hle)
      have a := ih (ne_bot_of_gt lt)
      have b := Submodule.finrank_lt_finrank_of_lt lt
      omega
  intro j w h
  by_contra hn
  have ne : tail (K := K) v w.length ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨_,atLevel v j w le_rfl,hn⟩
  have := bound _ ne
  exact ne (Submodule.finrank_eq_zero.mp (by omega))

include step in
theorem generate (hgen : level (K := K) v (fun _ => True) = ⊤) :
    initial (K := K) v (Module.finrank K V) = ⊤ := by
  have bound (n : ℕ) (hne : initial (K := K) v n ≠ ⊤) :
      n ≤ Module.finrank K (initial (K := K) v n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have lt : initial (K := K) v n < initial v (n+1) := by
        refine lt_of_le_not_ge (mono v (fun _ _ => by omega)) ?_
        intro h
        apply hne
        apply top_unique
        rw [← hgen]
        apply Submodule.span_le.mpr
        rintro _ ⟨j,w,_,rfl⟩
        exact (initial_fixed T v step (stable_initial T v step h)
          (n+1+w.length) (by omega)).1 (atLevel v j w (by omega))
      exact Nat.succ_le_of_lt ((ih (ne_top_of_lt lt)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt lt))
  by_contra h
  have a := bound _ h
  have b := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
  rw [finrank_top] at b
  omega
end HilbertQuarter.WordFiltration
