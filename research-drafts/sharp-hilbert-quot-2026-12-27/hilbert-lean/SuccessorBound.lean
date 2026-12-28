import Successors

/-!
# A uniform bound for subspaces in a sum of weighted successor ideals
-/
noncomputable section
namespace HilbertQuarter.Sample
open Branch Matrix Polynomial Invariant Plucker Parameters
variable {J U I B K F : Type} [Field K] [Field F] [Algebra K F]

theorem param_rational [Fintype B] (M : Matrix I B K[X]) (t : F) :
    Rational (generated K (fun _ : Unit => t)) (M.map (aeval t)).mulVecLin := by
  intro E f v
  apply commute_matrix _ f v
  intro i j
  let L := generated K (fun _ : Unit => t)
  have ht : t ∈ L := mem K (fun _ : Unit => t) ()
  let a : L := ⟨t,ht⟩
  have he := E.algebraMap_mem (aeval a (M i j))
  rw [← aeval_algebraMap_apply F a (M i j)] at he
  exact he

theorem transported [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    {P : U → Matrix I I K[X]} {A : U → Matrix B B K}
    (M : Matrix I B K[X]) (h : ∀ u, P u * M = M * (A u).map C)
    {t : F} (hi : Function.Injective (M.map (aeval t)).mulVec) :
    Dominates (generated K (fun _ : Unit => t)) (Invariant.extend A F) (atParam P t) := by
  apply embedding _ (param_rational M t) hi
  intro W hw u v hv
  have ha : ((A u).map C).map (aeval t) = Invariant.extend A F u := by
    ext i j
    simp [Invariant.extend]
  have he := congrArg (fun x : Matrix I B K[X] => x.map (aeval t)) (h u)
  simp only [Matrix.map_mul,ha] at he
  refine ⟨_,hw u v hv,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,atParam,mulVec_mulVec,mulVec_mulVec,he]

variable [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J]
  {H m : J → ℕ} {s : Finset (Term J U)} {w : J → U → ℕ}
  {σ : Keys m → Slope} {side : Keys m → Bool}

theorem successor_bound (K : Type) [Field K] [Infinite K]
    (hw : ∀ i, Allowed (weights w m i) (σ i) (side i))
    (hs : Enough w H m s) (hc : Closed w H s) :
    Bound (edges K (fun a : s => a.val)) ↑(total σ side / 2) := by
  obtain ⟨D⟩ := sorting K hw
  obtain ⟨v,hv⟩ := interpolation D hs
  apply Bound.family _ (D.special v (lengths H m))
  intro F _ _ t ht
  have he (u) : D.source v (lengths H m) u * matrix H s (D.form v) =
      matrix H s (D.form v) * (edges K (fun a : s => a.val) u).map C := by
    rw [map_edges]
    exact intertwine (p := D.form v) (fun i j => raw_order (D.good i) j) hc u
  intro W hW
  obtain ⟨Y,hY,hy⟩ := transported _ he (hv F t ht) W hW
  exact ⟨Y,D.kept v _ ht.ne_zero hY,hy⟩

end HilbertQuarter.Sample
