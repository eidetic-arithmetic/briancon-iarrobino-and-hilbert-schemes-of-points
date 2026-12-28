import MeshPrimaryCertificateSpread

/-! # Finite polynomial coordinates for the exact primary split -/

noncomputable section
open MvPolynomial

namespace HilbertQuarter.PrimaryCertificate

variable {I C V : Type}

abbrev SplitVariable (I C V : Type) :=
  (I ⊕ I × V × V) ⊕ (((C × V) ⊕ (V × C)) ⊕ (I × C × C))

/-- Every entry of the exact primary split is one polynomial variable. -/
def polynomialSplit (R : Type) [CommRing R] :
    Split I C V (MvPolynomial (SplitVariable I C V) R) where
  atPoint i := X (.inl (.inl i))
  centered i a b := X (.inl (.inr (i,a,b)))
  embed a b := X (.inr (.inl (.inl (a,b))))
  retract a b := X (.inr (.inl (.inr (a,b))))
  complementRows i a b := X (.inr (.inr (i,a,b)))

def Split.entries {G : Type} (D : Split I C V G) : SplitVariable I C V → G :=
  Sum.elim (Sum.elim D.atPoint (fun x => D.centered x.1 x.2.1 x.2.2))
    (Sum.elim (Sum.elim (fun x => D.embed x.1 x.2) (fun x => D.retract x.1 x.2))
      (fun x => D.complementRows x.1 x.2.1 x.2.2))

theorem polynomialSplit_eval {R G : Type} [CommRing R] [CommRing G] (f : R →+* G)
    (D : Split I C V G) :
    (polynomialSplit (I := I) (C := C) (V := V) R).map (eval₂Hom f D.entries) = D := by
  cases D
  simp [polynomialSplit,Split.map,Split.entries,Function.comp_def,Matrix.map,Matrix.of]
  exact ⟨rfl,rfl,rfl,rfl⟩

end HilbertQuarter.PrimaryCertificate
