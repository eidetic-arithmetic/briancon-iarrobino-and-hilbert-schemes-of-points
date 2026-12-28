import SortedFamily

/-!
# A polynomial matrix injective at one stays injective at a generic point
-/
noncomputable section
namespace HilbertQuarter.Branch
open Matrix Polynomial
variable {I J K F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] [Field F] [Algebra K F]

theorem generic_inj {t : F} (ht : Transcendental K t) {M : Matrix I J K[X]}
    (h : Function.Injective (M.map (aeval (1 : K))).mulVec) :
    Function.Injective (M.map (aeval t)).mulVec := by
  let A := M.map (aeval (1 : K))
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let B := (LinearMap.toMatrix' L).map C
  have he : (B*M).map (aeval (1 : K)) = 1 := by
    rw [Matrix.map_mul]
    have hb : B.map (aeval (1 : K)) = LinearMap.toMatrix' L := by ext i j; simp [B]
    rw [hb]
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,one_mulVec]
    exact LinearMap.congr_fun hL x
  have hn : (B*M).det ≠ 0 := by
    intro hz
    have hu := (aeval (1 : K)).toRingHom.map_det (B*M)
    change _ = ((B*M).map (aeval (1 : K))).det at hu
    rw [hz,_root_.map_zero,he,det_one] at hu
    exact zero_ne_one hu
  have hv : IsUnit ((B*M).map (aeval t)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hu := (aeval t).toRingHom.map_det (B*M)
    change aeval t (B*M).det = ((B*M).map (aeval t)).det at hu
    exact ht ⟨(B*M).det,hn,hu.trans hz⟩
  intro x y heq
  apply mulVec_injective_of_isUnit hv
  rw [Matrix.map_mul,← mulVec_mulVec,← mulVec_mulVec,heq]

end HilbertQuarter.Branch
