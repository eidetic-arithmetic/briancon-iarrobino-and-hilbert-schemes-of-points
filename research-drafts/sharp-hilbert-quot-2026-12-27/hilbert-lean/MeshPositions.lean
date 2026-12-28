import MeshCells
import MeshBorel

/-!
# Combining arbitrary independent subdivisions in all generator positions
-/
noncomputable section
namespace HilbertQuarter.Mesh
open Finset Box Sample Branch
variable {U : Type} [Fintype U] [DecidableEq U] {n e : ℕ}
  {s : Finset (Idx U e n)} {J : Fin e → Type}

abbrev Fib (s : Finset (Idx U e n)) (j : Fin e) := Box.fiber s j

def take (x : s) : Fib s x.val.1 :=
  ⟨x.val,mem_filter.mpr ⟨x.property,rfl⟩⟩

def give {j : Fin e} (x : Fib s j) : s :=
  ⟨x.val,(mem_filter.mp x.property).1⟩

omit [Fintype U] [DecidableEq U] in
theorem position {j : Fin e} (x : Fib s j) : x.val.1 = j :=
  (mem_filter.mp x.property).2

variable (P : ∀ j, Cells (J j) (Fib s j))

def joined : Cells (Sigma J) s where
  owner x := ⟨x.val.1,(P x.val.1).owner (take x)⟩
  potential x := (P x.val.1).potential (take x)
  pos h := congrArg Sigma.fst h
  mono {x y} h := by
    have hp := h.1
    obtain ⟨⟨i,x⟩,hx⟩ := x
    obtain ⟨⟨j,y⟩,hy⟩ := y
    change i = j at hp
    subst j
    exact (P i).mono h
  same {x y} h := by
    have hp : x.val.1 = y.val.1 := h.1
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    change i = j at hp
    subst j
    change _ ↔ Sigma.mk i _ = Sigma.mk i _
    simp only [Sigma.mk.inj_iff,heq_iff_eq,true_and]
    exact (P i).same h


variable [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
  (D : ∀ j, (P j).Data)

def combine : (joined P).Data where
  weights q := (D q.1).weights q.2
  height q := (D q.1).height q.2
  copies q := (D q.1).copies q.2
  slopes k := (D k.1.1).slopes ⟨k.1.2,k.2⟩
  side k := (D k.1.1).side ⟨k.1.2,k.2⟩
  positive q := (D q.1).positive q.2
  fits x := (D x.val.1).fits (take x)
  allowed i := (D i.1.1).allowed ⟨i.1.2,i.2⟩
  enough := by
    rintro ⟨j,l⟩ k hk T hT
    apply (D j).enough l k hk T
    intro β hβ
    obtain ⟨⟨x,hx,hβ'⟩,hdeg⟩ := hT β hβ
    have hp : x.val.1 = j := congrArg Sigma.fst hx
    obtain ⟨⟨i,y⟩,hx'⟩ := x
    change i = j at hp
    subst i
    have hh : (P j).owner (take ⟨(j,y),hx'⟩) = l := by
      simpa [joined,Cells.terms,Sigma.mk.inj_iff] using hx
    exact ⟨⟨take ⟨(j,y),hx'⟩,hh,hβ'⟩,hdeg⟩

def localKeys (j : Fin e) :
    Keys (D j).copies ≃
      (univ.filter (fun k : Keys (combine P D).copies => k.1.1 = j) : Finset _) :=
  { toFun := fun k => ⟨⟨⟨j,k.1⟩,k.2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    invFun := fun k => by
      obtain ⟨⟨⟨i,l⟩,x⟩,hk⟩ := k
      have hi : i = j := (mem_filter.mp hk).2
      subst i
      exact ⟨l,x⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨⟨i,l⟩,x⟩,hk⟩
      have hi : i = j := (mem_filter.mp hk).2
      subst i
      rfl }

omit [DecidableEq U] in
theorem combine_mass :
    mass (combine P D).slopes (combine P D).side univ ≤
      ∑ j, mass (D j).slopes (D j).side univ := by
  refine (triangle _ _ univ fun k => k.1.1).trans_eq (sum_congr rfl fun j _ => ?_)
  exact mass_reindex _ _ _ (localKeys P D j) _ _ (fun _ => rfl) (fun _ => rfl)

end HilbertQuarter.Mesh
