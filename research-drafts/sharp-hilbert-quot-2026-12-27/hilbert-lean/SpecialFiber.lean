import Cone
import Normalize

/-!
# Specializing a family of invariant subspaces

No commutativity between the operators, flatness of their subspace
scheme, or ideal-theoretic lifting assumption is required. We may keep
any number of tied terms in the matrices at zero.
-/
noncomputable section
namespace HilbertQuarter.Plucker
open Parameters Polynomial
open scoped Polynomial
variable {K L R S I J U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype I] [Fintype J] [DecidableEq J]

def atParam (A : U → Matrix I I K[X]) (t : R) (u : U) :=
  (A u).map (aeval t)

omit [Fintype I] in
theorem at_map (A : U → Matrix I I K[X]) (t : R) (f : R →ₐ[K] S) :
    (fun u => (atParam A t u).map f.toRingHom) = atParam A (f t) := by
  funext u
  ext i j
  exact (aeval_algHom_apply f t (A u i j)).symm

theorem extend {A : U → Matrix I I K[X]} {t : L} {V : Matrix I J L}
    (h : Stable (atParam A t) V) :
    Valid (atParam A (Cone.param K t (minor V))) (Cone.hom K t (minor V)) := by
  let D := Cone.B K t (minor V)
  let ι := D.val
  apply reflect ι.toRingHom Subtype.val_injective
  rw [at_map]
  let f : L →ₐ[K] L[X] := IsScalarTower.toAlgHom K L L[X]
  have hs := stable_map h f.toRingHom
  rw [at_map] at hs
  have e : ι.toRingHom ∘ Cone.hom K t (minor V) = (X : L[X]) • minor (V.map f.toRingHom) := by
    funext q
    change X * f.toRingHom (minor V q) = X * minor (V.map f.toRingHom) q
    rw [minor_map]
  rw [e]
  exact valid hs X

theorem specialize (A : U → Matrix I I K[X]) (t : L) (ht : Transcendental K t)
    {V : Matrix I J L} {p : J → I} (hp : rows p V = 1) (hs : Stable (atParam A t) V) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (q : J → I) (W : Matrix I J F),
      rows q W = 1 ∧ Stable (atParam A (0 : F)) W ∧
      count (generated K (fun _ : Unit => t)) (entries V) ≤ count K (entries W) := by
  obtain ⟨F,_,_,f,hf,hc⟩ :=
    Cone.specialize K t (minor V) ht p (at_pivot hp).1
  have hv := (extend hs).map f.toRingHom
  rw [at_map,hf] at hv
  let E := generated K (fun _ : Unit => t)
  rw [merge,one ht,minor_count E hp,add_comm] at hc
  obtain ⟨q,W,hq,hW,hw⟩ := rank_recovery K hv (le_trans le_add_self hc)
  exact ⟨F,inferInstance,inferInstance,q,W,hq,hW,Cardinal.add_one_le_add_one_iff.mp
    (hc.trans hw)⟩

end HilbertQuarter.Plucker
