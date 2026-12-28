import MeshJetRigidity

/-!
# Extracting free jet positions over the original field

Multiples of one missing term in a position force distinct missing
terms at a larger depth. Degree-compatible pivots then identify the
jet positions whose canonical coefficient map is injective.
-/
noncomputable section
namespace HilbertQuarter.Box
open Finset Matrix
open scoped Classical BigOperators

variable {U F : Type} [Fintype U] [DecidableEq U] [Field F] {e n : ℕ}

private theorem full_early_card (d : ℕ) :
    (early (univ : Finset (Idx U e n)) d).card = e*(jetExponents U n d).card := by
  let E : ↥(early (univ : Finset (Idx U e n)) d) ≃ Fin e × ↥(jetExponents U n d) :=
    { toFun := fun b => (b.val.1,⟨b.val.2,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b.property).2⟩⟩)
      invFun := fun v => ⟨(v.1,v.2.val),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v.2.property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr E

/-- A missing term below depth s forces all its multiples by monomials
of degree at most t-s to be missing below depth t. -/
theorem missing_multiples (O : Finset (Idx U e n)) (hO : Down O)
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    (failedPositions O s).card*(jetExponents U n (t-s+1)).card ≤
      e*(jetExponents U n t).card - (early O t).card := by
  let bad := failedPositions O s
  let low := jetExponents U n (t-s+1)
  let big := early (univ : Finset (Idx U e n)) t
  let missing := big \ early O t
  have hx (j : bad) : ∃ x ∈ jetExponents U n s, (j.val,x) ∉ O :=
    (mem_filter.mp j.property).2
  choose a ha haO using hx
  have hsum (v : bad × ↥low) :
      (∑ i, ((a v.1 i).val + (v.2.val i).val)) < t := by
    have h₁ := (mem_filter.mp (ha v.1)).2
    have h₂ := (mem_filter.mp v.2.property).2
    rw [sum_add_distrib]
    omega
  let q (v : bad × ↥low) : U → Fin n := fun i =>
    ⟨(a v.1 i).val+(v.2.val i).val,
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
        ((hsum v).trans_le htn)⟩
  let f (v : bad × ↥low) : ↥missing :=
    ⟨(v.1.val,q v),mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hsum v⟩,fun hy =>
        haO v.1 (hO (x := (v.1.val,a v.1)) (y := (v.1.val,q v)) ⟨rfl,fun i => by
          change (a v.1 i).val ≤ (a v.1 i).val+(v.2.val i).val
          exact Nat.le_add_right _ _⟩ (mem_filter.mp hy).1)⟩⟩
  have hf : Function.Injective f := by
    intro v w he
    have hpos : v.1 = w.1 := Subtype.ext (congrArg (fun b => b.val.1) he)
    refine Prod.ext hpos (Subtype.ext (funext fun i => Fin.ext ?_))
    have hq := congrArg (fun b => (b.val.2 i).val) he
    change (a v.1 i).val+(v.2.val i).val = (a w.1 i).val+(w.2.val i).val at hq
    rw [hpos] at hq
    omega
  have hsub : early O t ⊆ big := by
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩
  simpa only [Fintype.card_prod,Fintype.card_coe,missing,big,card_sdiff,inter_eq_left.mpr hsub,
    full_early_card] using Fintype.card_le_of_injective f hf

/-- The coefficient space supported on the chosen generator positions
and exponents below the stated depth. -/
def positionTerms (P : Finset (Fin e)) (d : ℕ) : Finset (Idx U e n) :=
  (early univ d).filter fun b => b.1 ∈ P

def positionJetMap (W : Submodule F (Idx U e n → F)) (P : Finset (Fin e)) (d : ℕ) :
    (positionTerms (U := U) (n := n) P d → F) →ₗ[F]
      ((Idx U e n → F) ⧸ (W ⊔ tailSpace F U e n d)) :=
  (W ⊔ tailSpace F U e n d).mkQ.comp (Band.includeVec _)

/-- Multiplication by a variable on the selected free jets. -/
def positionAction (P : Finset (Fin e)) (d : ℕ) (i : U) :
    Module.End F (positionTerms (U := U) (n := n) P d → F) :=
  (Band.cut _ (nil F U e n) i).mulVecLin

/-- Multiplication by a variable on the quotient at the chosen depth. -/
def jetAction (W : Submodule F (Idx U e n → F)) (hw : Plucker.Kept (nil F U e n) W)
    (d : ℕ) (i : U) : Module.End F ((Idx U e n → F) ⧸ (W ⊔ tailSpace F U e n d)) :=
  (W ⊔ tailSpace F U e n d).mapQ _ (action F U e n i) (by
    apply sup_le
    · exact fun v hv => Submodule.mem_sup_left (hw i v hv)
    · intro v hv
      apply Submodule.mem_sup_right
      exact fun b hb => (Nat.le_succ d).trans (raise i hv b hb))

/-- The canonical coefficient map intertwines each variable action.
The truncated source has one copy for each selected generator. -/
theorem positionJetMap_intertwines (W : Submodule F (Idx U e n → F))
    (hw : Plucker.Kept (nil F U e n) W) (P : Finset (Fin e)) (d : ℕ) (i : U)
    (v : positionTerms (U := U) (n := n) P d → F) :
    positionJetMap W P d (positionAction P d i v) =
      jetAction W hw d i (positionJetMap W P d v) := by
  let S := positionTerms (U := U) (n := n) P d
  let y := action F U e n i (Band.includeVec S v)
  have href : positionAction P d i v = y ∘ Subtype.val :=
    (Band.restrict_action S (nil F U e n) i v).symm
  have hy : y - Band.includeVec S (y ∘ Subtype.val) ∈ tailSpace F U e n d := by
    intro b hb
    by_contra! hd
    by_cases hS : b ∈ S
    · simp [Band.includeVec,hS] at hb
    have hval : y b ≠ 0 := by simpa [Band.includeVec,hS] using hb
    change (nil F U e n i *ᵥ Band.includeVec S v) b ≠ 0 at hval
    rw [Matrix.mulVec,dotProduct] at hval
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hval
    obtain ⟨ha₁,ha₂⟩ := mul_ne_zero_iff.mp ha
    have haS : a ∈ S := by by_contra hn; simp [Band.includeVec,hn] at ha₂
    have hp : b.1 = a.1 := by
      by_cases hin : (a.2 i).val+1 < n
      · have he : b = up a i hin := by
          simpa [nil,shift,column,hin,up] using ha₁
        rw [he]
        rfl
      · simp [nil,shift,column,hin] at ha₁
    exact hS (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,hp.symm ▸ (mem_filter.mp haS).2⟩)
  have hz := (Submodule.Quotient.mk_eq_zero (W ⊔ tailSpace F U e n d)).mpr
    (Submodule.mem_sup_right hy)
  change (W ⊔ tailSpace F U e n d).mkQ (y - Band.includeVec S (y ∘ Subtype.val)) = 0 at hz
  rw [map_sub,sub_eq_zero] at hz
  rw [href]
  exact hz.symm

private theorem injective_positionJetMap {I : Type} [Fintype I] [DecidableEq I]
    {p : I → Idx U e n} {X : Matrix (Idx U e n) I F} {a : Idx U e n → ℕ}
    (h : Echelon.Ordered a p X)
    (ha : ∀ b c, degree b < degree c → a b < a c)
    (d : ℕ) (P : Finset (Fin e))
    (hP : ∀ j ∈ P, j ∉ failedPositions (Echelon.standard p) d) :
    Function.Injective (positionJetMap (Plucker.space X) P d) := by
  let S := positionTerms (U := U) (n := n) P d
  have hS : S ⊆ early (Echelon.standard p) d := by
    intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    have hd := (mem_filter.mp hb₁).2
    refine mem_filter.mpr ⟨?_,hd⟩
    by_contra hbad
    exact hP b.1 hb₂ (mem_filter.mpr ⟨mem_univ _,b.2,
      mem_filter.mpr ⟨mem_univ _,hd⟩,hbad⟩)
  apply (LinearMap.ker_eq_bot).mp ?_
  apply bot_unique
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hmem : Band.includeVec S v ∈ LinearMap.ker (truncate p X d) := by
    rw [truncate_ker h ha]
    exact (Submodule.Quotient.mk_eq_zero _).mp hv
  rw [LinearMap.mem_ker] at hmem
  have hproj : Band.includeVec S v ∘ p = 0 := by
    funext j
    have hpj : p j ∉ S := fun hp =>
      (Echelon.mem_standard _).mp ((mem_filter.mp (hS hp)).1) ⟨j,rfl⟩
    simp [Band.includeVec,hpj]
  change v = 0
  funext b
  have he := congrFun hmem ⟨b.val,hS b.property⟩
  change Band.includeVec S v b.val - X.mulVecLin (Band.includeVec S v ∘ p) b.val = 0 at he
  rw [hproj,map_zero,Pi.zero_apply,sub_zero] at he
  simpa [Band.includeVec,b.property] using he

/-- Intrinsic defect controls how many positions must be discarded to
obtain an injective low-degree coefficient map over the given field. -/
theorem ground_jet_positions {r : ℕ} [NeZero n] (u : U ≃ Fin r)
    (W : Submodule F (Idx U e n → F)) (hw : Plucker.Kept (nil F U e n) W)
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    ∃ P : Finset (Fin e),
      e - jetDefect W t / (jetExponents U n (t-s+1)).card ≤ P.card ∧
      Function.Injective (positionJetMap W P s) := by
  let a : Idx U e n → ℕ := weight (priority e n u) Fin.val
  obtain ⟨S,p,X,h⟩ := Echelon.choose (P := fun Y => Y = W) a ⟨W,rfl⟩
  have hW : Plucker.space X = W := h.chosen
  let O := Echelon.standard p
  have hO : Down O := down (priority_inj u) h.ordered (hW.symm ▸ hw)
  have hjet : jetRank W t = (early O t).card := by
    rw [← hW]
    exact jet_eq h.ordered (fun _ _ => degree_lt_weight u) t
  let bad := failedPositions O s
  let P := (univ : Finset (Fin e)) \ bad
  have hcount : bad.card*(jetExponents U n (t-s+1)).card ≤ jetDefect W t := by
    rw [jetDefect,hjet]
    exact missing_multiples O hO hst htn
  have hnonempty : 0 < (jetExponents U n (t-s+1)).card :=
    card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  refine ⟨P,?_,?_⟩
  · have hbad := (Nat.le_div_iff_mul_le hnonempty).mpr hcount
    simpa only [P,card_sdiff,inter_univ,card_univ,Fintype.card_fin] using Nat.sub_le_sub_left hbad e
  · rw [← hW]
    exact injective_positionJetMap h.ordered (fun _ _ => degree_lt_weight u) s P
      (fun j hj => (mem_sdiff.mp hj).2)

end HilbertQuarter.Box
