import MeshGoodReady

/-! # An actual central subdivision at one admissible mesh scale -/

noncomputable section
namespace HilbertQuarter.Mesh.CentralReady
open scoped Classical BigOperators
open Box Branch Staircase MeshOptimize

variable {U K : Type} [Fintype U] [DecidableEq U] [Field K] {p q e n k j w : ℕ}
  {u : U ≃ Fin (p+(q+1)+1)} {S O : Finset (Idx U e n)} {pos : Fin e}

omit [Fintype U] [DecidableEq U] in
theorem parent_trunc_of_grid (T : CentralReady u S (height u O pos) k j w)
    (hgrid : ∀ i, T.layout.root i+k^j*(k*w) ≤ n)
    (P : Parent (p+(q+1)) k j) (i : Fin (p+(q+1))) :
    T.layout.parentOrigin P i+k*w ≤ n := by
  have h := Nat.mul_le_mul_right (k*w) (Nat.succ_le_of_lt ((pathEquiv k j P) i).isLt)
  rw [Nat.succ_mul] at h
  exact (by unfold CentralLayout.parentOrigin child; omega :
    T.layout.parentOrigin P i+k*w ≤ T.layout.root i+k^j*(k*w)).trans (hgrid i)

/-- Assemble the actual central subdivision from one ready mesh and its
admissible numerical parameters. The positive plan is priced jointly
and the same subdivision satisfies the area-deficit alternative. -/
theorem central_instance (T : CentralReady u S (height u O pos) k j w)
    {μ M ε η : ℝ} (A : CentralPositiveScales (p+(q+1)) μ M ε η)
    (hO : Down O) (hBorel : Borel K u O) (hpos : T.layout.position = pos)
    (hp : q+1 ≤ p) (hq : p ≤ q+2)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hM : 1 ≤ M) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hbound : T.bound ≤ M)
    (hP : A.P₀ ≤ k*w) (hw : (w : ℝ) ≤ ((k*w : ℕ) : ℝ)/A.K₀)
    (herr₀ : 0 ≤ T.err) (herr : T.err ≤ A.κ*((k*w : ℕ) : ℝ))
    (hradius : (T.radius : ℝ) ≤ A.κ*((k*w : ℕ) : ℝ))
    (hgrid : ∀ i, T.layout.root i+k^j*(k*w) ≤ n)
    (hcap : ∀ l : T.PositiveParents μ,
      height u O pos (fun i => T.layout.parentOrigin l.val i+(k*w)/2)+(k*w)/8 < n)
    (hmean : ∀ l : T.PositiveParents μ, T.fit l.val =
      fun i => slope (fun x => (height u O pos x : ℝ)) (k*w) (T.layout.parentOrigin l.val) i)
    (hdiv : denominator A.s ∣ k*w)
    {δ Rvolume : ℝ} (hδ : 0 ≤ δ) (hRvolume : 0 < Rvolume)
    (hwidth : ∀ l : T.PositiveParents μ, ∀ i,
      ((k*w : ℕ) : ℝ) ≤ δ*((T.layout.parentOrigin l.val i : ℝ)+1))
    (hVolume : ((1+δ)/(1-ε))*(size O pos : ℝ) ≤
      Rvolume^(p+(q+1)+1)/(↑(p+(q+1)+1).factorial : ℝ))
    (Rflat : ℕ)
    (hRflat : T.stripRadius μ + T.err + (↑(p+(q+1)) : ℝ)*(((k*w : ℕ) : ℝ)*μ) ≤ Rflat)
    (hthin : 2*Rflat+1 ≤ k*w)
    {Hbad β : ℝ}
    (hHbad : ∀ x y, T.badBase ≤ x → T.badBase ≤ y →
      (height u O pos x : ℝ) - height u O pos y ≤ Hbad)
    (hβ : (T.badGrid.card : ℝ) ≤ ((k : ℝ)^(j+1))^(p+(q+1))*β) :
    ∃ D : T.cells.Data,
      let m := p+(q+1)
      let d := denominator A.s
      let N := numeratorCap A.s M ε
      let C := (Fintype.card (Core m (fun _ : T.PositiveParents μ => k*w) d) : ℝ)
      let H := simplexArea m Rvolume
      let F := (positiveFee d N : ℝ)
      let ρ := (1+η)^m-1
      let spill := Real.sqrt ((d : ℝ)*N*(ρ*C)^2+2*F*(ρ*C))
      let flat := centralFactor m * ((k : ℝ)^(j+1)*w)^m *
        ((2*Rflat+1 : ℕ)/((k*w : ℕ) : ℝ))
      let bad := centralFactor m * ((k : ℝ)^(j+1)*w)^m * Real.sqrt β *
        Real.sqrt (β*(1+(2*T.radius+1)/w) + (m : ℝ)*((3*Hbad)/(k : ℝ)^(j+1))/w)
      C ≤ H/(d : ℝ) ∧
      mass D.slopes D.side Finset.univ ≤
        Real.sqrt (2*(H^2/4+((d : ℝ)*N+F)*C))+spill+flat+bad ∧
        (∀ ζ : ℝ, 0 < ζ → ζ ≤ 1/2 → (d : ℝ)*C ≤ (1-ζ)*H →
          (d : ℝ)*N*C ≤ (ζ^2/(4*(↑(m+1) : ℝ)))*H^2/4 →
          mass D.slopes D.side Finset.univ <
            Real.sqrt (2*((1-ζ^2/(4*(↑(m+1) : ℝ)))^2*H^2/4+F*C))+spill+flat+bad) ∧
        (∀ l : T.PositiveParents μ, ∀ i, 1-ε ≤ T.fit l.val i) := by
  let m := p+(q+1)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hPositive (l : T.PositiveParents μ) : Nonempty (T.PositiveData l.val A.s M ε η) :=
    A.positive_data_of_ready T hO hBorel (by omega) hμ hμ₁ hM hP hw herr₀ herr hradius
      l.val l.property.1 l.property.2 (fun i => (T.fit_bounds l.val i).2.trans hbound)
      (T.parent_trunc_of_grid hgrid l.val) (hcap l)
  let P (l : T.PositiveParents μ) := Classical.choice (hPositive l)
  obtain ⟨positive,harea,hpos,hstrict⟩ :=
    T.joint_positive_ready hO hpos hM hε hε₁ hmean hgrid hdiv hp hq P hδ hRvolume hwidth hVolume
  obtain ⟨D,hD⟩ := T.central_data hm μ Rflat hRflat hthin hHbad hβ positive
  have hd : 0 < (denominator A.s : ℝ) := by unfold denominator; positivity
  refine ⟨D,(le_div_iff₀ hd).mpr (by simpa only [mul_comm] using harea),?_,?_,fun l => (P l).fit_low⟩
  · exact hD.trans (add_le_add (add_le_add hpos (le_refl _)) (le_refl _))
  · intro ζ hζ hζ₁ hdeficit hround
    exact hD.trans_lt (add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le (hstrict ζ hζ hζ₁ hdeficit hround) (le_refl _)) (le_refl _))

end HilbertQuarter.Mesh.CentralReady
