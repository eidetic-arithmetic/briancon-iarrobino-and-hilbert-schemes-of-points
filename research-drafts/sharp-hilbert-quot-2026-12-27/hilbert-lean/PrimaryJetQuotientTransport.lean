import PrimaryJetFiber

/-! # Transport of the intrinsic primary jet along ambient module isomorphisms -/

noncomputable section
open scoped Pointwise

namespace HilbertQuarter.PrimaryCertificate
open SmoothJets

variable {F S M N : Type} [Field F] [CommRing S] [Algebra F S]
    [AddCommGroup M] [Module S M] [Module F M] [IsScalarTower F S M]
    [AddCommGroup N] [Module S N] [Module F N] [IsScalarTower F S N]

/-- An ambient-module equivalence induces a linear equivalence of the
depth quotients over the actual jet algebra. -/
def depthQuotientEquiv (x : S →ₐ[F] F) (d : ℕ) (E : M ≃ₗ[S] N) :
    letI := depthQuotientModule (M := M) x d
    letI := depthQuotientModule (M := N) x d
    depthQuotient (M := M) x d ≃ₗ[Jet x d] depthQuotient (M := N) x d := by
  letI := depthQuotientModule (M := M) x d
  letI := depthQuotientModule (M := N) x d
  let U := Submodule.Quotient.equiv (depthFiltration (M := M) x d)
    (depthFiltration (M := N) x d) E (by
      change ((RingHom.ker x.toRingHom ^ d : Ideal S) • (⊤ : Submodule S M)).map E.toLinearMap =
        (RingHom.ker x.toRingHom ^ d : Ideal S) • (⊤ : Submodule S N)
      rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr E.surjective])
  refine { U.toAddEquiv with map_smul' := ?_ }
  intro a z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact U.map_smul a z

variable (x : S →ₐ[F] F) {v : ℕ} (hv : 0 < v)

/-- Mapping the ambient augmentation power into a larger jet gives
exactly the corresponding power of the residue ideal in that jet. -/
theorem map_augmentation_power (d : ℕ) :
    Ideal.map (algebraMap S (Jet x v)) (RingHom.ker x.toRingHom ^ d) =
      RingHom.ker (residue x hv).toRingHom ^ d := by
  rw [Ideal.map_pow]
  congr 1
  let f : S →+* Jet x v := algebraMap S (Jet x v)
  let g := (residue x hv).toRingHom
  have h : g.comp f = x.toRingHom := rfl
  have hker : RingHom.ker x.toRingHom = Ideal.comap f (RingHom.ker g) :=
    (congrArg RingHom.ker h).symm.trans (RingHom.comap_ker g f).symm
  calc
    Ideal.map f (RingHom.ker x.toRingHom) = Ideal.map f (Ideal.comap f (RingHom.ker g)) :=
      congrArg (Ideal.map f) hker
    _ = RingHom.ker g := by rw [Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective]

section Restriction

variable (M' : Type) [AddCommGroup M'] [Module (Jet x v) M']

/-- The ambient action inherited from a module over a larger pointed jet. -/
abbrev restrictJetModule : Module S M' :=
  Module.compHom M' (algebraMap S (Jet x v))

theorem restrictJetModule_tower :
    letI := restrictJetModule (v := v) x M'
    IsScalarTower S (Jet x v) M' := by
  let _ := restrictJetModule (v := v) x M'
  refine ⟨fun a b z => ?_⟩
  change (algebraMap S (Jet x v) a * b) • z = algebraMap S (Jet x v) a • b • z
  exact mul_smul _ _ _

variable [Module F M'] [IsScalarTower F (Jet x v) M']

theorem restrictJetModule_baseTower :
    letI := restrictJetModule (v := v) x M'
    IsScalarTower F S M' := by
  let _ := restrictJetModule (v := v) x M'
  refine ⟨fun c a z => ?_⟩
  change (algebraMap S (Jet x v) (c • a)) • z = c • (algebraMap S (Jet x v) a • z)
  rw [show algebraMap S (Jet x v) (c • a) = c • algebraMap S (Jet x v) a from
    map_smul (IsScalarTower.toAlgHom F S (Jet x v)) c a,smul_assoc]

end Restriction

section LargerJet

variable [Module (Jet x v) M] [IsScalarTower S (Jet x v) M]

abbrev largerDepthFiltration (d : ℕ) : Submodule (Jet x v) M :=
  RingHom.ker (residue x hv).toRingHom ^ d • ⊤

abbrev largerDepthQuotient (d : ℕ) :=
  M ⧸ largerDepthFiltration (M := M) x hv d

omit [Module F M] [IsScalarTower F S M] in
/-- The intrinsic depth filtration agrees with first restricting to
a larger finite neighborhood and then truncating there. -/
theorem depthFiltration_eq_larger (d : ℕ) :
    depthFiltration (M := M) x d = (largerDepthFiltration (M := M) x hv d).restrictScalars S := by
  have h := Submodule.restrictScalars_map_smul_eq
    (RingHom.ker x.toRingHom ^ d) (⊤ : Submodule (Jet x v) M)
  rw [map_augmentation_power x hv d] at h
  exact h.symm

/-- Compatibility with ambient scalars identifies a smaller jet
computed in the larger finite neighborhood with the intrinsic jet. -/
def depthQuotientEquiv_larger (d : ℕ) [Module (Jet x d) (largerDepthQuotient (M := M) x hv d)]
    (h : ∀ (a : S) (z : largerDepthQuotient (M := M) x hv d),
      (Ideal.Quotient.mk _ a : Jet x d) • z = a • z) :
    letI := depthQuotientModule (M := M) x d
    depthQuotient (M := M) x d ≃ₗ[Jet x d] largerDepthQuotient (M := M) x hv d := by
  letI := depthQuotientModule (M := M) x d
  let E := (Submodule.quotEquivOfEq _ _ (depthFiltration_eq_larger (M := M) x hv d)).trans
    (Submodule.Quotient.restrictScalarsEquiv S (largerDepthFiltration (M := M) x hv d))
  refine { E.toAddEquiv with map_smul' := ?_ }
  intro a z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  change E (a • z) = (Ideal.Quotient.mk _ a : Jet x d) • E z
  rw [h,E.map_smul]

end LargerJet
end HilbertQuarter.PrimaryCertificate
