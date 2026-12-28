import MeshRigidityArea
import MeshGoodReady

/-! # The uniform rigidity area gap for the actual central price grid -/

noncomputable section
namespace HilbertQuarter.Mesh.CentralReady
open scoped Classical BigOperators
open Box Staircase MeshRigidity MeshCharge MeshOptimize Finset

variable {U : Type} [Fintype U] {p q e n k j w : ℕ}
  {u : U ≃ Fin (p + q + 1)} {S O : Finset (Idx U e n)} {pos : Fin e}

private theorem degree_transport {x : Grid p q n}
    (ix : Fin p ⊕ Fin q ≃ Fin (p+q)) :
    MeshRigidity.degree (Equiv.arrowCongr ix (Equiv.refl (Fin n)) x) = X x + Y x := by
  unfold MeshRigidity.degree X Y
  calc
    _ = ∑ i : Fin p ⊕ Fin q, (((x i).val : ℝ) + 1) := by
      symm
      apply Fintype.sum_equiv ix
      intro i
      simp
    _ = _ := Fintype.sum_sum_type _

set_option maxHeartbeats 400000 in
/-- The missing exponent is tested at the same position as the positive
parent grid. The moment bound uses the actual parent-average slopes. -/
theorem central_rigidity_area (T : CentralReady u S (height u O pos) k j w)
    (μ : ℝ) (hO : Down O) (hm : 0 < p + q)
    (hfit : ∀ b : T.PositiveParents μ, T.fit b.val =
      fun i => slope (fun x => (height u O pos x : ℝ)) (k*w) (T.layout.parentOrigin b.val) i)
    (hgrid : ∀ i, T.layout.root i + k^j*(k*w) ≤ n)
    {d : ℕ} (hdiv : d ∣ k*w)
    {ε R δ γ : ℝ} (hε : 0 < ε) (hR : 0 < R) (hN : R ≤ n)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hγsmall : γ ≤ rigidityMargin (p+q) ε)
    (hroot : ∀ i, (T.layout.root i : ℝ) ≤ rigidityMargin (p+q) ε * R)
    (hsmall : ((k*w : ℕ) : ℝ) ≤ rigidityMargin (p+q) ε * R)
    (hwidth : ∀ b : T.PositiveParents μ, ∀ i,
      ((k*w : ℕ) : ℝ) ≤ δ * ((T.layout.parentOrigin b.val i : ℝ) + 1))
    (hlower : ∀ b : T.PositiveParents μ, ∀ i, 1 - γ ≤ T.fit b.val i)
    (hVolume : ((1+δ)/(1-γ)) * (size O pos : ℝ) ≤
      R^(p+q+1)/(↑(p+q+1).factorial : ℝ))
    {a : Idx U e n} (hpos : a.1 = pos) (ha : a ∉ O)
    (hmissing : ((∑ i, exponents a i) : ℕ) ≤ (1-ε) * R) :
    (d : ℝ) * (Fintype.card (Core (p+q) (fun _ : T.PositiveParents μ => k*w) d) : ℝ) ≤
      (1 - rigidityLoss (p+q) ε) * simplexArea (p+q) R := by
  let m := p + q
  let I := T.PositiveParents μ
  let P := k * w
  let g (x : Point (Fin m)) : ℝ := height u O pos x
  have hP : 0 < P := Nat.mul_pos T.layout.posChildren T.layout.posWidth
  let addr : I ↪ Digit (Fin m) (k ^ j) :=
    ⟨fun b => pathEquiv k j b.val, fun _ _ he => Subtype.ext ((pathEquiv k j).injective he)⟩
  obtain ⟨φ, hφ⟩ := digit_parent_grid T.layout.root addr hgrid
  let ix : Fin p ⊕ Fin q ≃ Fin m := finSumFinEquiv
  let coordEq (x : ℕ) : (Fin p ⊕ Fin q → Fin x) ≃ Digit (Fin m) x :=
    Equiv.arrowCongr ix (Equiv.refl _)
  let Ξ : I × Digit (Fin m) P ≃ Lattice p q (fun _ : I => P) :=
    ((Equiv.prodCongr (Equiv.refl I) (coordEq P).symm).trans (Equiv.sigmaEquivProd I _).symm)
  let A : AlignedCubes (Fin m) I P n :=
    ⟨T.layout.root, fun b i => (addr b i).val,
      (Ξ.toEmbedding.trans φ).trans (coordEq n).toEmbedding,
      fun b z i => by
        change (φ ⟨b, (coordEq P).symm z⟩ (ix.symm i)).val = _
        rw [hφ b ((coordEq P).symm z) (ix.symm i)]
        simp [coordEq, ix, P]⟩
  have horig (b : I) : A.origin b = T.layout.parentOrigin b.val := rfl
  have hdeg_charge : ∑ x ∈ A.sites, MeshRigidity.degree x =
      cubeVolume φ (fun _ => 1) (fun _ => 1) 1 := by
    apply (A.sum_sites MeshRigidity.degree).trans
    unfold cubeVolume
    apply Finset.sum_equiv Ξ (fun _ => by simp)
    intro x _
    change MeshRigidity.degree (coordEq n (φ (Ξ x))) = _
    rw [degree_transport ix]
    simp
  have hMoment : ∑ x ∈ A.sites, MeshRigidity.degree x ≤
      (m : ℝ) * (R ^ (m+1) / (↑(m+1).factorial : ℝ)) := by
    rw [hdeg_charge]
    have h₁ (b : I) (i : Fin p) : ((1 : ℕ) : ℝ) / (1 : ℕ) ≤
        slope g P (T.layout.parentOrigin b.val) (Fin.castAdd q i) + γ := by
      have h := hlower b (Fin.castAdd q i)
      rw [hfit b] at h
      simp only [Nat.cast_one, div_one]
      linarith only [h]
    have h₂ (b : I) (i : Fin q) : ((1 : ℕ) : ℝ) / (1 : ℕ) ≤
        slope g P (T.layout.parentOrigin b.val) (Fin.natAdd p i) + γ := by
      have h := hlower b (Fin.natAdd p i)
      rw [hfit b] at h
      simp only [Nat.cast_one, div_one]
      linarith only [h]
    have H := staircase_cube_volume u O hO pos φ
      (fun b => T.layout.parentOrigin b.val) (fun _ => 1) (fun _ => 1) 1 Nat.one_pos (fun _ => hP)
      (fun _ => ⟨le_rfl,le_rfl⟩) (fun b x i => hφ b x i) hδ hγ hγ₁ hwidth h₁ h₂
    refine H.trans ?_
    have HH := mul_le_mul_of_nonneg_left hVolume (Nat.cast_nonneg (α := ℝ) m)
    linarith only [HH]
  have hsplit : (∑ i, exponents a i) = (∑ i, base u a i) + last u a := by
    calc
      _ = ∑ i : Fin (m + 1), exponents a (u.symm i) :=
        Fintype.sum_equiv u _ _ (fun i => by simp)
      _ = _ := by rw [Fin.sum_univ_castSucc]; rfl
  have hmiss : ((∑ i, base u a i) : ℕ) + (last u a : ℝ) ≤ (1-ε) * R := by
    rw [← Nat.cast_add, ← hsplit]
    exact hmissing
  have hcap (x : Point (Fin m)) (hx : base u a ≤ x) : g x ≤ last u a := by
    dsimp [g]
    rw [← hpos]
    exact_mod_cast height_cap u hO ha hx
  have hi : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i⟩ := hi
  have hslopes (b : I) : 1 - γ ≤ slope g P (A.origin b) i := by
    rw [horig]
    simpa only [hfit b] using hlower b i
  have harea := A.area_deficit i (base u a) (last u a) hP hR hN hε
    (by simpa only [Fintype.card_fin] using hroot) (by simpa only [Fintype.card_fin] using hsmall)
    hmiss g (cast_height_antitone u hO pos) (fun _ => by positivity) hcap hγ
    (by simpa only [Fintype.card_fin] using hγsmall) hslopes
    (by simpa only [Fintype.card_fin] using hMoment)
  have hcard : A.sites.card = d * Fintype.card (Core m (fun _ : I => P) d) := by
    calc
      _ = Fintype.card I * P ^ m := by simpa only [Fintype.card_fin] using A.card_sites
      _ = _ := by
        rw [← positiveCore_mul hm hdiv]
        simp only [Core, Fintype.card_sigma, Fintype.card_fin, sum_const, nsmul_eq_mul, card_univ]
        exact Nat.mul_left_comm (Fintype.card I) d (positiveCore m P d)
  rw [hcard, Nat.cast_mul] at harea
  simpa only [Fintype.card_fin] using harea

end HilbertQuarter.Mesh.CentralReady
