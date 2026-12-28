import LayerMaps

/-!
# Homomorphism spaces on nilpotent subquotients

For every family of intertwining maps, the dimension detected modulo
the target bottom space is at most the scalar product of the profiles.
-/
noncomputable section
namespace HilbertQuarter.PowerProfile
open Module Join
variable {F V W Z Y : Type} [Field F] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup Z] [AddCommGroup Y] [Module F V] [Module F W] [Module F Z] [Module F Y]
  {A B : Submodule F V} {C D : Submodule F W} {H : Submodule F Z}
  {U : End F V} {S : End F W}

theorem maps_levels (h : Stable U A B) (g : Stable S D C) {f : V →ₗ[F] W}
    (ht : ∀ a ∈ A, f a ∈ D) (hb : ∀ a ∈ B, f a ∈ C)
    (he : ∀ a ∈ A, S (f a) - f (U a) ∈ C)
    (j : ℕ) : level U A B j ≤ (level S D C j).comap f := by
  induction j with
  | zero =>
    rw [level_zero h.le,level_zero g.le]
    exact fun _ ha => ht _ ha
  | succ j ih =>
    rw [next h.small,next g.small]
    apply sup_le
    · rintro _ ⟨v,hv,rfl⟩
      have hv' : v ∈ A := (show level U A B j ≤ A from sup_le
        (by rintro _ ⟨x,hx,rfl⟩; exact h.big.power j _ hx) h.le) hv
      exact Submodule.mem_sup.mpr ⟨_,⟨f v,ih hv,rfl⟩,_,
        C.neg_mem (he v hv'),by abel⟩
    · exact fun v hv => (show C ≤ (level S D C j).map S ⊔ C from le_sup_right) (hb v hv)

variable [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F Z]

def pairing (U : End F V) (A B : Submodule F V) (S : End F W) (D C : Submodule F W) (m : ℕ) :=
  ∑ j ∈ Finset.range m, drop U A B j * drop S D C j

theorem hom_bound (h : Stable U A B) (g : Stable S D C) (T : Z →ₗ[F] V →ₗ[F] W)
    (ht : H ≤ sends T A D) (hb : H ≤ sends T B C)
    (he : ∀ z ∈ H, ∀ a ∈ A, S (T z a) - T z (U a) ∈ C)
    (R : Z →ₗ[F] Y) (hr : H ⊓ sends T A C ≤ LinearMap.ker R) {m : ℕ} (hm : U^m = 0) :
    finrank F (H.map R) ≤ pairing U A B S D C m := by
  let L (j : ℕ) := H ⊓ sends T (level U A B j) C
  have step (j : ℕ) : finrank F (L (j+1)) ≤
      finrank F (L j) + drop U A B j * drop S D C j := by
    have hs : L (j+1) ≤ sends T (level U A B j) (room S (level S D C j) C) := by
      intro z hz a ha
      have ha' : a ∈ A := (show level U A B j ≤ A from sup_le
        (by rintro _ ⟨x,hx,rfl⟩; exact h.big.power j _ hx) h.le) ha
      have hx : U a ∈ level U A B (j+1) := by
        rw [next h.small]
        exact Submodule.mem_sup.mpr ⟨_,⟨a,ha,rfl⟩,0,B.zero_mem,add_zero _⟩
      exact ⟨maps_levels h g (f := T z) (ht hz.1) (hb hz.1) (he z hz.1) j ha,
        (C.sub_mem_iff_left (hz.2 _ hx)).mp (he z hz.1 a ha')⟩
    have hq : L (j+1) ≤ sends T (level U A B (j+1)) C := inf_le_right
    have hx := layer_maps T (decreases h.big B j) (g.nested j).inside hs hq
    have hle : L (j+1) ⊓ sends T (level U A B j) C ≤ L j :=
      inf_le_inf_right _ inf_le_left
    rw [width g j]
    exact hx.trans (Nat.add_le_add_right (Submodule.finrank_mono hle) _)
  have part (k : ℕ) : finrank F (L k) ≤ finrank F (L 0) + pairing U A B S D C k := by
    induction k with
    | zero => simp [pairing]
    | succ k ih =>
      rw [pairing,Finset.sum_range_succ,← add_assoc]
      exact (step _).trans (Nat.add_le_add_right ih _)
  have endL : L m = H := by rw [show L m = H ⊓ _ from rfl,last hm,inf_eq_left.mpr hb]
  have start : L 0 ≤ H ⊓ LinearMap.ker R := by
    unfold L
    rw [level_zero h.le]
    exact le_inf inf_le_left hr
  have hh := part m
  rw [endL] at hh
  have := Submodule.finrank_mono start
  have := LinearIndex.rank_null H R
  omega

end HilbertQuarter.PowerProfile
