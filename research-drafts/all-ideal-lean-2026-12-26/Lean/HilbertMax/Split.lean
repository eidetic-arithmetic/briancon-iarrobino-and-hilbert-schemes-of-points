import HilbertMax.Centered

/-!
# Tangents at a disjoint union

For coprime ideals, Chinese remaindering splits both the quotient and
the tangent space. To recover the tangent vector on one component,
multiply its argument by an element in the other ideal congruent to
one on the chosen component, then project.
-/

noncomputable section
namespace HilbertMax

open Module

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

variable {r : ℕ} {K : Type*} [Field K] {I J L : Ideal (Poly K r)}

def splitQ (h : IsCoprime J L) : (Poly K r ⧸ J ⊓ L) ≃ₗ[Poly K r]
    ((Poly K r ⧸ J) × (Poly K r ⧸ L)) :=
  let f := (projQ (show J ⊓ L ≤ J from inf_le_left)).prod (projQ inf_le_right)
  LinearEquiv.ofBijective f (by
    have he : (f : _ → _) = (Ideal.quotientInfEquivQuotientProd J L h : _ → _) := by
      funext x
      apply Prod.ext
      · exact (Ideal.quotientInfEquivQuotientProd_fst J L h x).symm
      · exact (Ideal.quotientInfEquivQuotientProd_snd J L h x).symm
    rw [he]
    exact (Ideal.quotientInfEquivQuotientProd J L h).bijective)

theorem split_length (h : IsCoprime J L) [FiniteDimensional K (Poly K r ⧸ J)]
    [FiniteDimensional K (Poly K r ⧸ L)] : lengthK (J ⊓ L) = lengthK J + lengthK L := by
  rw [lengthK,((splitQ h).restrictScalars K).finrank_eq,Module.finrank_prod]
  rfl

private def intoInter (_le : I ≤ J) (e : Poly K r) (he : ∀ x ∈ J, e * x ∈ I) : J →ₗ[Poly K r] I :=
  { toFun x := ⟨e * x.val,he _ x.property⟩
    map_add' x y := Subtype.ext (mul_add e x.val y.val)
    map_smul' a x := Subtype.ext (mul_left_comm e a x.val) }

private def restrictComponent (le : I ≤ J) (e : Poly K r) (he : ∀ x ∈ J, e * x ∈ I) :
    Tangent I →ₗ[K] Tangent J where
  toFun f := (projQ le).comp (f.comp (intoInter le e he))
  map_add' := by
    intro f g; apply LinearMap.ext; intro x
    exact map_add (projQ le) _ _
  map_smul' := by
    intro t f; apply LinearMap.ext; intro x
    exact LinearMap.map_smul_of_tower (projQ le) t _

private theorem act_one (e : Poly K r) (he : 1 - e ∈ J) (z : Poly K r ⧸ J) :
    e • z = z := by
  have hz := quo_annihilate (I := J) ⟨1-e,he⟩ z
  change (1-e) • z = 0 at hz
  rw [sub_smul,one_smul,sub_eq_zero] at hz
  exact hz.symm

private theorem restrict_apply (le : I ≤ J) (e : Poly K r) (he : ∀ x ∈ J, e * x ∈ I)
    (h1 : 1 - e ∈ J) (f : Tangent I) (x : I) :
    restrictComponent le e he f (Submodule.inclusion le x) = projQ le (f x) := by
  change projQ le (f (e • x)) = _
  rw [map_smul,map_smul,act_one e h1]

private theorem restrict_inverse (le : I ≤ J) (e : Poly K r) (he : ∀ x ∈ J, e * x ∈ I)
    (h1 : 1 - e ∈ J) (f : Tangent I) (g : Tangent J)
    (hf : ∀ x : I, projQ le (f x) = g (Submodule.inclusion le x)) :
    restrictComponent le e he f = g := by
  apply LinearMap.ext
  intro x
  change projQ le (f (intoInter le e he x)) = g x
  rw [hf]
  change g (e • x) = _
  rw [map_smul,act_one e h1]

theorem split_tangent_equiv (h : IsCoprime J L) :
    Nonempty (Tangent (J ⊓ L) ≃ₗ[K] Tangent J × Tangent L) := by
  obtain ⟨u,hu,v,hv,h1⟩ := Ideal.isCoprime_iff_exists.mp h
  have hj : 1 - v ∈ J := by rw [← h1,add_sub_cancel_right]; exact hu
  have hl : 1 - u ∈ L := by rw [← h1,add_sub_cancel_left]; exact hv
  have hj' : ∀ x ∈ J, v * x ∈ J ⊓ L :=
    fun x hx => ⟨J.mul_mem_left _ hx,L.mul_mem_right _ hv⟩
  have hl' : ∀ x ∈ L, u * x ∈ J ⊓ L :=
    fun x hx => ⟨J.mul_mem_right _ hu,L.mul_mem_left _ hx⟩
  let F := (restrictComponent inf_le_left v hj').prod (restrictComponent inf_le_right u hl')
  refine ⟨LinearEquiv.ofBijective F ⟨?_,?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have hj0 : restrictComponent inf_le_left v hj' f = 0 := congrArg Prod.fst hf
    have hl0 : restrictComponent inf_le_right u hl' f = 0 := congrArg Prod.snd hf
    apply LinearMap.ext
    intro x
    apply (splitQ h).injective
    change splitQ h (f x) = splitQ h 0
    rw [map_zero]
    apply Prod.ext
    · exact (restrict_apply inf_le_left v hj' hj f x).symm.trans
        (LinearMap.congr_fun hj0 _)
    · exact (restrict_apply inf_le_right u hl' hl f x).symm.trans
        (LinearMap.congr_fun hl0 _)
  · rintro ⟨g,t⟩
    let B := (g.comp (Submodule.inclusion (show J ⊓ L ≤ J from inf_le_left))).prod
      (t.comp (Submodule.inclusion inf_le_right))
    let f := (splitQ h).symm.toLinearMap.comp B
    have he (x) : splitQ h (f x) = B x := (splitQ h).apply_symm_apply _
    exact ⟨f,Prod.ext
      (restrict_inverse inf_le_left v hj' hj f g (fun x => congrArg Prod.fst (he x)))
      (restrict_inverse inf_le_right u hl' hl f t (fun x => congrArg Prod.snd (he x)))⟩

theorem split_tang (h : IsCoprime J L) [FiniteDimensional K (Poly K r ⧸ J)]
    [FiniteDimensional K (Poly K r ⧸ L)] : tang (J ⊓ L) = tang J + tang L := by
  obtain ⟨e⟩ := split_tangent_equiv h
  have := tangent_finite J
  have := tangent_finite L
  rw [tang,e.finrank_eq,Module.finrank_prod]
  rfl

end HilbertMax
