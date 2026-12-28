import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ParameterField

/-!
# Homogeneous coordinates for invariant subspaces

The identities are polynomial and valid over commutative rings. In
particular they survive specialization, including at singular fibers.
The index set for minors includes repeated rows, which give zero.
-/
noncomputable section
namespace HilbertQuarter.Plucker
open Matrix

variable {R S I J U : Type} [CommRing R] [CommRing S]
    [Fintype J] [DecidableEq J]

def rows (p : J → I) (X : Matrix I J R) := X.submatrix p id

def minor (X : Matrix I J R) (p : J → I) := (rows p X).det

def frame (w : (J → I) → R) (p : J → I) :=
  Matrix.of (fun i j => w (Function.update p j i))

def entries (X : Matrix I J R) : I × J → R := fun a => X a.1 a.2

omit [DecidableEq J] in
theorem rows_mul (p : J → I) (X : Matrix I J R) (Y : Matrix J J R) :
    rows p (X * Y) = rows p X * Y := by
  rw [rows,submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
  rfl

omit [DecidableEq J] [Fintype J] in
theorem rows_smul (p : J → I) (a : R) (X : Matrix I J R) :
    rows p (a • X) = a • rows p X := rfl

omit [Fintype J] in
theorem frame_smul (w : (J → I) → R) (p : J → I) (a : R) :
    frame (a • w) p = a • frame w p := rfl

theorem frame_minor (X : Matrix I J R) (p : J → I) :
    frame (minor X) p = X * (rows p X).adjugate := by
  ext i j
  have eq : rows (Function.update p j i) X = (rows p X).updateRow j (X i) := by
    ext k l
    by_cases h : k = j
    · simp [rows,h]
    · simp [rows,h]
  change (rows (Function.update p j i) X).det = _
  rw [eq,← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  simp [Matrix.mul_apply,mulVec,dotProduct,mul_comm]

theorem at_pivot {X : Matrix I J R} {p : J → I} (h : rows p X = 1) :
    minor X p = 1 ∧ frame (minor X) p = X := by
  rw [minor,frame_minor,h,det_one,adjugate_one,Matrix.mul_one]
  exact ⟨rfl,rfl⟩

theorem selected (X : Matrix I J R) (z : R) (p : J → I) :
    rows p (frame (z • minor X) p) = (z • minor X) p • (1 : Matrix J J R) := by
  rw [frame_smul,frame_minor,rows_smul,rows_mul,mul_adjugate,smul_smul]
  rfl

theorem proportional (X : Matrix I J R) (z : R) (p q : J → I) :
    (z • minor X) p * minor (frame (z • minor X) p) q =
      ((z • minor X) p)^Fintype.card J * (z • minor X) q := by
  have h : (rows p X).det * (rows p X).adjugate.det =
      (rows p X).det ^ Fintype.card J := by
    rw [← det_mul,mul_adjugate,det_smul,det_one,mul_one]
  rw [frame_smul,frame_minor,minor,rows_smul,rows_mul,det_smul,det_mul]
  simp only [Pi.smul_apply,smul_eq_mul,minor,mul_pow]
  rw [← h]
  ac_rfl

variable [Fintype I]

def Stable (A : U → Matrix I I R) (X : Matrix I J R) : Prop :=
  ∀ u, ∃ B : Matrix J J R, A u * X = X * B

theorem invariant {A : U → Matrix I I R} {X : Matrix I J R} (h : Stable A X)
    (z : R) (p : J → I) (u : U) :
    (z • minor X) p • (A u * frame (z • minor X) p) =
      frame (z • minor X) p * rows p (A u * frame (z • minor X) p) := by
  obtain ⟨B,hB⟩ := h u
  rw [frame_smul,frame_minor,Matrix.mul_smul,← Matrix.mul_assoc,hB,
    Matrix.mul_assoc,rows_smul,rows_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,← Matrix.mul_assoc (rows p X).adjugate,adjugate_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul]
  simp only [Pi.smul_apply,smul_eq_mul,minor,smul_smul]
  congr 1
  ac_rfl

omit [DecidableEq J] in
theorem stable_map {A : U → Matrix I I R} {X : Matrix I J R} (h : Stable A X)
    (f : R →+* S) : Stable (fun u => (A u).map f) (X.map f) := by
  intro u
  obtain ⟨B,hB⟩ := h u
  exact ⟨B.map f,by rw [← Matrix.map_mul,hB,Matrix.map_mul]⟩

end HilbertQuarter.Plucker
