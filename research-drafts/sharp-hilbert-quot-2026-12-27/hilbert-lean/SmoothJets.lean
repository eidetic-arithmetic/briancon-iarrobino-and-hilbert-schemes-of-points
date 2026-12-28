import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace HilbertQuarter.SmoothJets

variable {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

/-- The finite neighborhood of an augmented point. -/
abbrev Jet (x : R →ₐ[K] K) (n : ℕ) := R ⧸ RingHom.ker x.toRingHom ^ n

/-- The augmentation of a nonzero-order finite neighborhood. -/
def residue (x : R →ₐ[K] K) {n : ℕ} (hn : 0 < n) : Jet x n →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ x fun _ h =>
    RingHom.mem_ker.mp (by
      have hle := Ideal.pow_le_pow_right (I := RingHom.ker x.toRingHom) (Nat.succ_le_of_lt hn)
      rw [pow_one] at hle
      exact hle h)

@[simp] theorem residue_mk (x : R →ₐ[K] K) {n : ℕ} (hn : 0 < n) (a : R) :
    residue x hn (Ideal.Quotient.mk _ a) = x a := rfl

theorem residue_surjective (x : R →ₐ[K] K) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (residue x hn) :=
  fun a => ⟨algebraMap K (Jet x n) a, (residue x hn).commutes a⟩

theorem residue_ker_pow (x : R →ₐ[K] K) {n : ℕ} (hn : 0 < n) :
    RingHom.ker (residue x hn).toRingHom ^ n = ⊥ := by
  let J : Ideal R := RingHom.ker x.toRingHom
  let π := Ideal.Quotient.mk (J ^ n)
  have hcomp : (residue x hn).toRingHom.comp π = x.toRingHom := rfl
  have hker : RingHom.ker (residue x hn).toRingHom = J.map π := by
    rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective
      (RingHom.ker (residue x hn).toRingHom), RingHom.comap_ker, hcomp]
  rw [hker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

section Map

variable (f : R →ₐ[K] S) (x : S →ₐ[K] K) (n : ℕ)

/-- The homomorphism on finite neighborhoods induced by a map of augmented algebras. -/
def map : Jet (x.comp f) n →ₐ[K] Jet x n :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ K (RingHom.ker x.toRingHom ^ n)).comp f) <| by
      intro a ha
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.le_comap_pow f.toRingHom n ha

@[simp] theorem map_mk (a : R) :
    map f x n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := rfl

end Map

section Etale

variable [Algebra R S] [IsScalarTower K R S] [Algebra.FormallyEtale R S]

local notation "f" => IsScalarTower.toAlgHom K R S

/-- A formally étale map induces an isomorphism on all finite neighborhoods of a
point with the same augmentation field. The forward map is the original homomorphism. -/
noncomputable def etaleEquiv (x : S →ₐ[K] K) {n : ℕ} (hn : 0 < n) :
    Jet (x.comp f) n ≃ₐ[K] Jet x n := by
  let y := x.comp f
  letI : Algebra R K := y.toRingHom.toAlgebra
  letI : IsScalarTower K R K := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (y.commutes a).symm)
  let xr : S →ₐ[R] K := ⟨x.toRingHom, fun _ => rfl⟩
  let yr : Jet y n →ₐ[R] K := ⟨(residue y hn).toRingHom, fun _ => rfl⟩
  let πs := Ideal.Quotient.mkₐ R (RingHom.ker x.toRingHom ^ n)
  let πr := Ideal.Quotient.mkₐ K (RingHom.ker y.toRingHom ^ n)
  let back := Algebra.FormallySmooth.liftOfSurjective xr yr
    (residue_surjective y hn) ⟨n, residue_ker_pow y hn⟩
  have hback : yr.comp back = xr := Algebra.FormallySmooth.comp_liftOfSurjective ..
  have back_zero : ∀ a ∈ RingHom.ker x.toRingHom ^ n, back a = 0 := by
    have hk : Ideal.map (back : S →+* Jet y n) (RingHom.ker x.toRingHom) ≤
        RingHom.ker yr.toRingHom := by
      rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]
      exact le_of_eq (congrArg (fun g : S →ₐ[R] K => RingHom.ker g.toRingHom) hback).symm
    have hp := pow_le_pow_left' hk n
    rw [← Ideal.map_pow, residue_ker_pow y hn] at hp
    exact fun a ha => Ideal.mem_bot.mp (hp (Ideal.mem_map_of_mem _ ha))
  let b : Jet x n →ₐ[K] Jet y n := Ideal.Quotient.liftₐ _
    (back.restrictScalars K) back_zero
  let ar : Jet y n →ₐ[R] Jet x n := ⟨(map f x n).toRingHom, fun _ => rfl⟩
  let sr : Jet x n →ₐ[R] K := ⟨(residue x hn).toRingHom, fun _ => rfl⟩
  have hf : sr.comp ar = yr := by
    ext z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  have hrs : sr.comp πs = xr := rfl
  have H : ar.comp back = πs := Algebra.FormallyUnramified.lift_unique' sr
    ⟨n, residue_ker_pow x hn⟩ _ _ (by rw [← AlgHom.comp_assoc, hf, hback, hrs])
  refine AlgEquiv.ofAlgHom (map f x n) b ?_ ?_
  · ext z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact AlgHom.congr_fun H a
  · ext z
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact back.commutes a

@[simp] theorem etaleEquiv_mk (x : S →ₐ[K] K) {n : ℕ} (hn : 0 < n) (a : R) :
    etaleEquiv x hn (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := rfl

end Etale

section Polynomial

variable {ι : Type*}

/-- Translating the coordinates by the point changes its augmentation to the origin. -/
noncomputable def translation (a : ι → K) : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K := by
  classical
  refine AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (a i))
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i)) ?_ ?_
  all_goals
    apply MvPolynomial.algHom_ext
    intro i
    simp

theorem aeval_comp_translation (a : ι → K) :
    (MvPolynomial.aeval a).comp (translation a).toAlgHom =
      MvPolynomial.aeval (fun _ : ι => (0 : K)) := by
  apply MvPolynomial.algHom_ext
  intro i
  classical
  simp [translation]

theorem ker_aeval_zero :
    RingHom.ker (MvPolynomial.aeval (fun _ : ι => (0 : K))).toRingHom =
      MvPolynomial.idealOfVars ι K := by
  ext p
  rw [RingHom.mem_ker]
  change MvPolynomial.aeval (fun _ : ι => (0 : K)) p = 0 ↔ _
  rw [MvPolynomial.aeval_zero',
    Algebra.algebraMap_self_apply, ← pow_one (MvPolynomial.idealOfVars ι K),
    MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h a ha
    have : a = 0 := by
      apply (Finsupp.degree_eq_zero_iff a).mp
      omega
    simpa [this, MvPolynomial.constantCoeff] using h
  · intro h
    simpa [MvPolynomial.constantCoeff] using h 0 (by simp)

/-- The finite neighborhood of a point of affine space, in translated coordinates. -/
noncomputable def polynomialEquiv (y : MvPolynomial ι K →ₐ[K] K) (n : ℕ) :
    (MvPolynomial ι K ⧸ MvPolynomial.idealOfVars ι K ^ n) ≃ₐ[K] Jet y n := by
  let a : ι → K := fun i => y (MvPolynomial.X i)
  have hy : y = MvPolynomial.aeval a :=
    MvPolynomial.algHom_ext fun i => (MvPolynomial.aeval_X a i).symm
  let e := translation a
  have hker : RingHom.ker y.toRingHom =
      (MvPolynomial.idealOfVars ι K).map (e : MvPolynomial ι K →+* MvPolynomial ι K) := by
    rw [← ker_aeval_zero, ← aeval_comp_translation a, ← hy]
    change RingHom.ker y.toRingHom = (RingHom.ker (y.toRingHom.comp e.toRingHom)).map e.toRingHom
    rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective e.toRingHom e.surjective]
  exact Ideal.quotientEquivAlg _ _ e (by rw [Ideal.map_pow, ← hker])

end Polynomial

/-- The finite neighborhood of a rational point in a standard smooth algebra of
relative dimension `r` is the degree-`n` truncated algebra in `r` parameters. -/
theorem standardSmooth_jet (r : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension r K S]
    (x : S →ₐ[K] K) {n : ℕ} (hn : 0 < n) :
    Nonempty (Jet x n ≃ₐ[K]
      (MvPolynomial (Fin r) K ⧸ MvPolynomial.idealOfVars (Fin r) K ^ n)) := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial r K S
  let : Algebra (MvPolynomial (Fin r) K) S := g.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin r) K) S :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      exact (g.commutes a).symm)
  let : Algebra.Etale (MvPolynomial (Fin r) K) S := hg.toAlgebra
  exact ⟨((polynomialEquiv (x.comp g) n).trans (etaleEquiv x hn)).symm⟩

end HilbertQuarter.SmoothJets
