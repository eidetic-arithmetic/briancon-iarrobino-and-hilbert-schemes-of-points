import HilbertMax.DualPolynomial

/-!
# Graphs of tangent vectors

An ideal in the dual-number polynomial ring has two relevant ordinary
ideals, its reduction and the set of coefficients admitted in purely
infinitesimal elements. When both are `I`, the coefficients over each
element of `I` form one coset, and the resulting map is polynomial-linear.
-/

noncomputable section
namespace HilbertMax.FirstOrder
open Module MvPolynomial
open scoped DualNumber

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {r : ℕ} {K : Type*} [Field K] {I : Ideal (Poly K r)} {J : Ideal (Thick K r)}

def graph (f : Tangent I) : Ideal (Thick K r) where
  carrier := {p | ∃ h : base p ∈ I, quo I (part p) = f ⟨base p,h⟩}
  zero_mem' := by
    refine ⟨by rw [map_zero]; exact I.zero_mem,?_⟩
    have he : (⟨base (0 : Thick K r),by simp⟩ : I) = 0 := Subtype.ext (map_zero _)
    rw [he,part_zero,map_zero,map_zero]
  add_mem' := by
    rintro p q ⟨hp,hep⟩ ⟨hq,heq⟩
    have h : base (p+q) ∈ I := by rw [map_add]; exact I.add_mem hp hq
    have he : (⟨base (p+q),h⟩ : I) = ⟨base p,hp⟩ + (⟨base q,hq⟩ : I) :=
      Subtype.ext (map_add _ _ _)
    refine ⟨h,?_⟩
    rw [he,part_add,map_add,map_add,hep,heq]
  smul_mem' := by
    rintro p q ⟨hq,heq⟩
    have h : base (p*q) ∈ I := by rw [map_mul]; exact I.mul_mem_left _ hq
    have he : (⟨base (p*q),h⟩ : I) = base p • (⟨base q,hq⟩ : I) :=
      Subtype.ext (map_mul _ _ _)
    refine ⟨h,?_⟩
    change quo I (part (p*q)) = f ⟨base (p*q),h⟩
    rw [he,part_mul,map_add,quo_mul,quo_mul,heq,(quo_eq_zero _ _).mpr hq,smul_zero,
      add_zero,map_smul]

theorem mem_graph (f : Tangent I) (p : Thick K r) :
    p ∈ graph f ↔ ∃ h : base p ∈ I, quo I (part p) = f ⟨base p,h⟩ := Iff.rfl

theorem graph_reduction (f : Tangent I) : (graph f).map base = I := by
  ext p
  rw [Ideal.mem_map_iff_of_surjective base base_surjective]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (mem_graph f q |>.mp hq).choose
  intro h
  obtain ⟨q,hq⟩ := quo_surjective I (f ⟨p,h⟩)
  let x := liftPoly p + (ε : K[ε]) • liftPoly q
  have he : base x = p := by simp [x]
  have ht : part x = q := by simp [x,part_add]
  refine ⟨x,⟨he ▸ h,?_⟩,he⟩
  rw [ht,hq]
  exact congrArg f (Subtype.ext he.symm)

def Pure (I : Ideal (Poly K r)) (J : Ideal (Thick K r)) : Prop :=
  ∀ p ∈ J, base p = 0 → part p ∈ I

theorem graph_pure (f : Tangent I) : Pure I (graph f) := by
  rintro p ⟨h,he⟩ hp
  have hh : (⟨base p,h⟩ : I) = 0 := Subtype.ext hp
  rw [← quo_eq_zero,he,hh,map_zero]

theorem lifts (h : J.map base = I) (p : I) : ∃ x ∈ J, base x = p.val :=
  (Ideal.mem_map_iff_of_surjective base base_surjective).mp (h.symm ▸ p.property)

private theorem ideal_sub {R : Type*} [CommRing R] (L : Ideal R) {x y : R}
    (hx : x ∈ L) (hy : y ∈ L) : x-y ∈ L := L.sub_mem hx hy

theorem cosets (hp : Pure I J) {x y : Thick K r}
    (hx : x ∈ J) (hy : y ∈ J) (he : base x = base y) :
    quo I (part x) = quo I (part y) := by
  have hsub := @ideal_sub (Thick K r) inferInstance J x y hx hy
  have h := hp (x-y) hsub (by rw [map_sub,he,sub_self])
  have he' : part (x-y) = part x - part y := by
    rw [eq_sub_iff_add_eq,← part_add,sub_add_cancel]
  rwa [← sub_eq_zero,← map_sub,quo_eq_zero,← he']

theorem graph_unique (f g : Tangent I) (h : graph f = graph g) : f = g := by
  apply LinearMap.ext
  intro a
  obtain ⟨x,hx,he⟩ := lifts (graph_reduction f) a
  obtain ⟨hf,hef⟩ := (mem_graph f _).mp hx
  obtain ⟨hg,heg⟩ := (mem_graph g _).mp (h ▸ hx)
  have ht : (⟨base x,hf⟩ : I) = a := Subtype.ext he
  rw [ht] at hef heg
  exact hef.symm.trans heg

theorem graph_exists (h : J.map base = I) (hp : Pure I J) : ∃ f : Tangent I, graph f = J := by
  choose s hs he using lifts h
  let f : Tangent I := {
    toFun := fun p => quo I (part (s p))
    map_add' := by
      intro p q
      have hh := cosets hp (hs (p+q)) (J.add_mem (hs p) (hs q))
        (by rw [map_add,he,he,he]; rfl)
      rwa [part_add,map_add] at hh
    map_smul' := by
      intro a p
      have hh := cosets hp (hs (a • p)) (J.mul_mem_left (liftPoly a) (hs p))
        (by rw [map_mul,he,he,base_lift]; rfl)
      rw [part_mul,base_lift,part_lift,zero_mul,add_zero,quo_mul] at hh
      exact hh }
  refine ⟨f,?_⟩
  ext x
  rw [mem_graph]
  constructor
  · rintro ⟨hx,ht⟩
    let a : I := ⟨base x,hx⟩
    have hq : part x - part (s a) ∈ I := (quo_eq_zero _ _).mp ((map_sub _ _ _).trans
      (sub_eq_zero.mpr ht))
    obtain ⟨y,hy,hey⟩ := lifts h ⟨_,hq⟩
    have heq : x = s a + (ε : K[ε]) • y := by
      apply FirstOrder.ext
      · rw [map_add,base_eps,add_zero,he]
      · rw [part_add,part_eps,hey]
        exact (add_sub_cancel _ _).symm
    rw [heq]
    exact J.add_mem (hs a) (J.smul_of_tower_mem _ hy)
  intro hx
  have hx' : base x ∈ I := h ▸ Ideal.mem_map_of_mem base hx
  exact ⟨hx',cosets hp hx (hs ⟨_,hx'⟩) (he ⟨_,hx'⟩).symm⟩

end HilbertMax.FirstOrder
