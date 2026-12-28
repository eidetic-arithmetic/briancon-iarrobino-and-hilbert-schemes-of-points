import Plucker

/-!
# Polynomial identities on the affine cone over invariant subspaces
-/
noncomputable section
namespace HilbertQuarter.Plucker
open Matrix
variable {R S I J U : Type} [CommRing R] [CommRing S]
    [Fintype J] [DecidableEq J]

theorem minor_map (f : R →+* S) (X : Matrix I J R) (p : J → I) :
    f (minor X p) = minor (X.map f) p :=
  f.map_det (rows p X)

omit [Fintype J] [DecidableEq J] in
theorem smul_map (f : R →+* S) (b : R) (X : Matrix I J R) :
    (b • X).map f = f b • X.map f := by
  ext
  simp

omit [Fintype J] [DecidableEq J] in
theorem rows_map (f : R →+* S) (p : J → I) (X : Matrix I J R) :
    (rows p X).map f = rows p (X.map f) := rfl

omit [Fintype J] in
theorem frame_map (f : R →+* S) (w : (J → I) → R) (p : J → I) :
    (frame w p).map f = frame (f ∘ w) p := rfl

variable [Fintype I]

structure Valid (A : U → Matrix I I R) (w : (J → I) → R) : Prop where
  pivot (p : J → I) : rows p (frame w p) = w p • (1 : Matrix J J R)
  prop (p q : J → I) : w p * minor (frame w p) q = w p ^ Fintype.card J * w q
  inv (p : J → I) (u : U) : w p • (A u * frame w p) =
    frame w p * rows p (A u * frame w p)

theorem valid {A : U → Matrix I I R} {X : Matrix I J R} (h : Stable A X)
    (z : R) : Valid A (z • minor X) :=
  ⟨selected X z,proportional X z,invariant h z⟩

variable {A : U → Matrix I I R} {w : (J → I) → R}

theorem Valid.map (h : Valid A w) (f : R →+* S) :
    Valid (fun u => (A u).map f) (f ∘ w) := by
  constructor
  · intro p
    have hh := congrArg (fun M => Matrix.map M f) (h.pivot p)
    rw [rows_map,frame_map,smul_map,Matrix.map_one _ (map_zero _) (map_one _)] at hh
    exact hh
  · intro p q
    have hh := congrArg f (h.prop p q)
    rw [map_mul,minor_map,frame_map,map_mul,map_pow] at hh
    exact hh
  · intro p u
    have hh := congrArg (fun M => Matrix.map M f) (h.inv p u)
    rw [smul_map,Matrix.map_mul,Matrix.map_mul,rows_map,Matrix.map_mul,frame_map] at hh
    exact hh

theorem reflect (f : R →+* S) (hf : Function.Injective f)
    (h : Valid (fun u => (A u).map f) (f ∘ w)) : Valid A w := by
  constructor
  · intro p
    apply Matrix.map_injective hf
    dsimp only
    rw [rows_map,frame_map,smul_map,Matrix.map_one _ (map_zero _) (map_one _)]
    exact h.pivot p
  · intro p q
    apply hf
    rw [map_mul,minor_map,frame_map,map_mul,map_pow]
    exact h.prop p q
  · intro p u
    apply Matrix.map_injective hf
    dsimp only
    rw [smul_map,Matrix.map_mul,Matrix.map_mul,rows_map,Matrix.map_mul,frame_map]
    exact h.inv p u

end HilbertQuarter.Plucker
