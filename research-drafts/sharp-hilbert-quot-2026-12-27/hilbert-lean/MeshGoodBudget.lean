import MeshCentralBudget
import MeshPositiveChoices
import MeshParentGrid

/-! # Joint central positive labels and their numerical charge -/

noncomputable section
namespace HilbertQuarter.Mesh.CentralReady
open scoped Classical BigOperators
open Box Branch MeshCharge MeshOptimize Finset Sample Staircase

variable {U : Type} [Fintype U] [DecidableEq U] {m e n k j w : ℕ}
  {s : Finset (Box.Idx U e n)} {u : U ≃ Fin (m+1)}
  {g : Point (Fin m) → ℕ} (T : CentralReady u s g k j w)

variable {p q : ℕ}

omit [Fintype U] [DecidableEq U] in
private theorem parentGrid {u : U ≃ Fin (p+(q+1)+1)} {g : Point (Fin (p+(q+1))) → ℕ}
    (T : CentralReady u s g k j w)
    (μ : ℝ) (hfit : ∀ i, T.layout.root i+k^j*(k*w) ≤ n) :
    ∃ φ : Lattice p (q+1) (fun _ : T.PositiveParents μ => k*w) ↪ Grid p (q+1) n,
      ∀ b x i, (φ ⟨b,x⟩ i).val =
        T.layout.parentOrigin b.val (finSumFinEquiv i)+(x i).val := by
  let addr : T.PositiveParents μ ↪ Digit (Fin (p+(q+1))) (k^j) :=
    ⟨fun b => pathEquiv k j b.val,
      fun b c h => Subtype.ext ((pathEquiv k j).injective h)⟩
  obtain ⟨φ,hφ⟩ := digit_parent_grid T.layout.root addr hfit
  exact ⟨φ,fun b x i => hφ b x i⟩

omit [DecidableEq U] in
/-- Choose the assignments on every nonflat good parent together. Any
completion of the other labels keeps that joint positive mass bound
and the strict alternative when the positive base area is deficient. -/
theorem joint_positive {p q : ℕ} {u : U ≃ Fin (p+(q+1)+1)}
    {g : Point (Fin (p+(q+1))) → ℕ} (T : CentralReady u s g k j w) (μ : ℝ)
    (O : Finset (Box.Idx U e n)) (hO : Down O)
    (hheight : g = height u O T.layout.position)
    (hfit : ∀ b : T.PositiveParents μ, T.fit b.val =
      fun i => slope (fun x => (g x : ℝ)) (k*w) (T.layout.parentOrigin b.val) i)
    (hgrid : ∀ i, T.layout.root i+k^j*(k*w) ≤ n)
    {d M : ℕ} (hd : 0 < d) (hMd : d ≤ M) (hdiv : d ∣ k*w)
    (E : T.PositiveParents μ → ℕ) (a b : T.PositiveParents μ → Slope)
    (hp : q+1 ≤ p) (hq : p ≤ q+2)
    (hden : ∀ l, (a l).d = d ∧ (b l).d = d)
    (hmin : ∀ l, d ≤ (a l).a ∧ d ≤ (b l).a)
    (hmax : ∀ l, (a l).a ≤ M ∧ (b l).a ≤ M)
    {δ η κ R : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hη₁ : η < 1) (hR : 0 < R)
    (hwidth : ∀ l : T.PositiveParents μ, ∀ i,
      ((k*w : ℕ) : ℝ) ≤ δ*((T.layout.parentOrigin l.val i : ℝ)+1))
    (ha : ∀ l i, ((a l).a : ℝ)/d ≤ T.fit l.val (Fin.castAdd (q+1) i)+η)
    (hb : ∀ l i, ((b l).a : ℝ)/d ≤ T.fit l.val (Fin.natAdd p i)+η)
    (hE : ∀ l, ((E l : ℝ)+d)/((k*w : ℕ) : ℝ) ≤ κ)
    (hVolume : ((1+δ)/(1-η))*(size O T.layout.position : ℝ) ≤
      R^(p+(q+1)+1)/(↑(p+(q+1)+1).factorial : ℝ))
    (hLabel : ∀ l : T.PositiveParents μ, ∀ side : Fin (positiveCopies (p+(q+1)) (k*w) (E l) d) → Bool,
      ∃ D : T.cells.LabelData (l.val,none),
        ∃ key : Fin (positiveCopies (p+(q+1)) (k*w) (E l) d) ≃ Fin D.copies,
          (∀ i, D.slopes (key i) = if side i then a l else b l) ∧
            ∀ i, D.side (key i) = side i) :
    ∃ positiveData : ∀ l : T.PositiveParents μ, T.cells.LabelData (l.val,none),
      let C := (Fintype.card (Core (p+(q+1)) (fun _ : T.PositiveParents μ => k*w) d) : ℝ)
      let H := simplexArea (p+(q+1)) R
      let F := (positiveFee d M : ℝ)
      let ρ := (1+κ)^(p+(q+1))-1
      let spill := Real.sqrt ((d : ℝ)*M*(ρ*C)^2+2*F*(ρ*C))
      (d : ℝ)*C ≤ H ∧
      T.positivePlanMass positiveData ≤ Real.sqrt (2*(H^2/4+((d : ℝ)*M+F)*C))+spill ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → (d : ℝ)*C ≤ (1-ε)*H →
            (d : ℝ)*M*C ≤ (ε^2/(4*(↑(p+(q+1)+1) : ℝ)))*H^2/4 →
            T.positivePlanMass positiveData <
              Real.sqrt (2*((1-ε^2/(4*(↑(p+(q+1)+1) : ℝ)))^2*H^2/4+F*C))+spill := by
  let m := p+(q+1)
  let P := T.PositiveParents μ
  let L : P → ℕ := fun _ => k*w
  let ρ := (1+κ)^m-1
  have hL : 0 < k*w := Nat.mul_pos T.layout.posChildren T.layout.posWidth
  obtain ⟨φ,hφ⟩ := parentGrid T μ hgrid
  have hsum : cubeVolume φ (fun l => (a l).a) (fun l => (b l).a) d ≤
      (m : ℝ)*(R^(m+1)/(↑(m+1).factorial : ℝ)) := by
    have hpa (l : P) (i : Fin p) : ((a l).a : ℝ)/d ≤
        slope (fun x => (height u O T.layout.position x : ℝ)) (k*w)
          (T.layout.parentOrigin l.val) (Fin.castAdd (q+1) i)+η := by
      simpa only [hfit l,hheight] using ha l i
    have hpb (l : P) (i : Fin (q+1)) : ((b l).a : ℝ)/d ≤
        slope (fun x => (height u O T.layout.position x : ℝ)) (k*w)
          (T.layout.parentOrigin l.val) (Fin.natAdd p i)+η := by
      simpa only [hfit l,hheight] using hb l i
    have h := staircase_cube_volume u O hO T.layout.position φ
      (fun l => T.layout.parentOrigin l.val) (fun l => (a l).a) (fun l => (b l).a)
      d hd (fun _ => hL) hmin hφ hδ hη hη₁ hwidth hpa hpb
    refine h.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hVolume (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hmul]
  have hcopies : (Fintype.card (PositiveCopies m L E d) : ℝ) ≤
      (1+ρ)*(Fintype.card (Core m L d) : ℝ) := by
    have heq : 1+ρ = (1+κ)^m := by unfold ρ; ring
    rw [heq]
    exact positiveCopies_surplus (by omega) hd (fun _ => hL) (fun _ => hdiv) hE
  obtain ⟨side,harea,hbudget,hgap⟩ :=
    positive_budget φ a b hp hq hd hMd (fun _ => hdiv) hden hmin hmax hR hcopies hsum
  let σ (i : PositiveCopies m L E d) : Slope := if side i then a i.1 else b i.1
  choose Dp Ep hSp hDp using (fun l : P => hLabel l (fun i => side ⟨l,i⟩))
  let K := Keys (fun l : P => (Dp l).copies)
  let eqKeys : PositiveCopies m L E d ≃ K := Equiv.sigmaCongrRight Ep
  let keyEquiv : PositiveCopies m L E d ≃ (univ : Finset K) :=
    eqKeys.trans (Equiv.subtypeUnivEquiv (fun x : K => mem_univ x)).symm
  have hposMass : T.positivePlanMass Dp = mass σ side univ :=
    mass_reindex _ _ _ keyEquiv σ side
      (fun ⟨l,i⟩ => hSp l i) (fun ⟨l,i⟩ => hDp l i)
  refine ⟨Dp,harea,?_⟩
  rw [hposMass]
  exact ⟨hbudget,hgap⟩

end HilbertQuarter.Mesh.CentralReady
