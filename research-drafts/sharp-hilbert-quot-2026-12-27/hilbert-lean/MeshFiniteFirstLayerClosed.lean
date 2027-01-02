import MeshFiniteFirstLayerSequence
import GrassmannianProper

/-! # The closed retained-plane family at every admissible length -/

noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory

namespace HilbertQuarter.Mesh
open Box ChartRing Monomial Module Lower QuotScheme MvPolynomial
attribute [local instance] varType

/-- At every admissible length, the Grassmannian family over the ground
field is a closed immersion into the finite punctual presented Quot scheme. -/
theorem finiteDepth_obstructed_chart_and_grassmannian_closed_family (K : Type) [Field K]
    (m e d j n : ℕ) (hm : 0 < m) (he : 0 < e) (hd : 0 < d) (hdj : d < j)
    (hn : e*(jetExponents (Var m) (j+1) (j+1)).card ≤ n) :
    let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
    let b := e*layer m j-q*layer m (j-d)
    FirstLayerChartWithClosure K (Fin e) m d n q ((b-1)^2/4) ∧
    ∃ cap : ℕ,
      let J₀ := (idealOfVars (Var m) K)^cap
      let D := presentedConditions (e := e) (n := n) J₀
      let a := (b-1)/2
      ∃ f : grassmannianScheme K (b-1) ((b-1)-a) ⟶ D.cutScheme,
        f ≫ D.cutBase = grassmannianBase K (b-1) ((b-1)-a) ∧ IsClosedImmersion f := by
  let q := e ⌈/⌉ Fintype.card (FirstLayer (Var m) d)
  let b := e*layer m j-q*layer m (j-d)
  let a := (b-1)/2
  obtain ⟨hchart, cap, f, hbase, hmono⟩ :=
    finiteDepth_obstructed_chart_and_grassmannian_family K m e d j n hm he hd hdj hn
  let J₀ := (idealOfVars (Var m) K)^cap
  let D := presentedConditions (e := e) (n := n) J₀
  let _ : IsSeparated D.cutBase := presentedCut_isSeparated J₀
  let _ : IsProper (f ≫ D.cutBase) := by
    rw [hbase]
    exact grassmannianBase_isProper K (b-1) ((b-1)-a)
  exact ⟨hchart, cap, f, hbase,
    (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨IsProper.of_comp f D.cutBase, hmono⟩⟩

end HilbertQuarter.Mesh
