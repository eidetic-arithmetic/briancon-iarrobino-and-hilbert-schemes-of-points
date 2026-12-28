import ChartPoints
import Parameters

/-!
# Exact dimension test in terms of a single normalized matrix tuple

This avoids the algebraic closedness requirement for chain tests.
-/
noncomputable section
namespace HilbertQuarter
open ChartRing ChartPoints MatrixChart Jets Parameters Algebra

namespace ChartRank

attribute [local instance] varType

variable {m e n d : ℕ} (K : Type) [Field K] (L : Frame m e) [Finite (Col L)]
    (h : Valid L n) (p : Bool)

theorem entries {F : Type} [Field F] [Algebra K F] (f : ChartRing.Ring K L n p →ₐ[K] F) :
    count K (points K F L h p f).val = trdeg K f.range := by
  unfold ChartRing.Ring defining at f
  change trdeg K (adjoin K (Set.range (ChartPoints.entries (relations K L n p) f))) = _
  rw [adjoin_range_eq_range_aeval,from_entries,
    AffineRank.range_comp _ (Ideal.Quotient.mkₐ_surjective _ _)]
  rfl

include h in
theorem detect :
    (d : WithBot ℕ∞) ≤ ringKrullDim (ChartRing.Ring K L n p) ↔
      ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : Cell L → F),
        Normal L n p (ops L x) (generators L x) ∧ (d : Cardinal) ≤ count K x := by
  rw [AffineRank.detect (K := K)]
  constructor
  · rintro ⟨F,_,_,f,hf⟩
    refine ⟨F,inferInstance,inferInstance,_,(points K F L h p f).property,?_⟩
    rwa [entries]
  · rintro ⟨F,_,_,x,hx,hd⟩
    refine ⟨F,inferInstance,inferInstance,(points K F L h p).symm ⟨x,hx⟩,?_⟩
    rwa [← entries K L h,Equiv.apply_symm_apply]

include h in
theorem restriction (F : Type) [Field F] [Algebra K F] :
    ringKrullDim (ChartRing.Ring F L n p) ≤ ringKrullDim (ChartRing.Ring K L n p) := by
  rw [ringKrullDim,Order.krullDim]
  refine iSup_le fun s => ?_
  obtain ⟨E,_,_,x,hx,hr⟩ := (detect F L h p).mp (Order.LTSeries.length_le_krullDim s)
  let _ : Algebra K E := Algebra.compHom E (algebraMap K F)
  let _ : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  exact (detect K L h p).mpr ⟨E,inferInstance,inferInstance,x,hx,
    hr.trans (Parameters.restrict F x)⟩

end ChartRank

namespace Atlas

theorem restriction (K F : Type) [Field K] [Field F] [Algebra K F] (m e n : ℕ) (p : Bool) :
    dimension F m e n p ≤ dimension K m e n p := by
  refine iSup_le fun L => iSup_le fun h => ?_
  let _ := colType L h
  exact (ChartRank.restriction K L h p F).trans (le_iSup₂_of_le L h le_rfl)

open Lower in
theorem all_fields_lower (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ∃ C, ∀ e n : ℕ, 0 < e → C * e ≤ n → ∃ d : ℕ,
      e^2 * (fac (m+1)*n)^(2*m) * k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1) * (k+1)^(2*m*(m+1)) ∧
      ∀ (K : Type) [Field K] (p : Bool), ↑d ≤ dimension K m e n p := by
  obtain ⟨C,hC⟩ := uniform_lower m hm k
  refine ⟨C,fun e n he hn => ?_⟩
  obtain ⟨d,hd,h⟩ := hC e n he hn
  refine ⟨d,hd,fun K _ p => ?_⟩
  let F := FractionRing (Polynomial K)
  let _ : Infinite F := Infinite.of_injective _ (IsFractionRing.injective (Polynomial K) F)
  exact (h F p).trans (restriction K F m e n p)

end Atlas

end HilbertQuarter
