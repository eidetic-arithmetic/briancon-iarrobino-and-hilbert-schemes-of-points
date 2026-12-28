import StringRead

/-!
# A simultaneous coordinate projection onto the original strings
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {K F I : Type} [Field K] [Field F] [Algebra K F]
  {σ : I → Slope} {c : I → K} {h : ℕ} {P Q : List (Ray K)}

inductive Dir
  | u | y | x
  deriving DecidableEq

instance : Fintype Dir := ⟨{.u,.y,.x},by rintro (_|_|_) <;> simp⟩

def action (F : Type) [Field F] [Algebra K F] (P Q : List (Ray K)) :
    Dir → End F (Pts P ⊕ Pts Q → F)
  | .u => block (secondary F P) (secondary F Q)
  | .y => block 0 (primaryAction F Q)
  | .x => block (primaryAction F P) 0

def atString (F : Type) [Field F] [Algebra K F] (k : ℕ) (τ : Slope) (z : K) (b : Bool) :
    Dir → End F (Str F k)
  | .u => shift k τ.d
  | .y => if b then 0 else scaled k τ.a (algebraMap K F z)
  | .x => if b then scaled k τ.a (algebraMap K F z) else 0

structure Look (F : Type) [Field F] [Algebra K F] (P Q : List (Ray K)) (h : ℕ)
    (τ : Slope) (c : K) (b : Bool) {k : ℕ} (g : Fin k → Pts P ⊕ Pts Q) : Prop where
  inj : Function.Injective g
  code : ∀ l, Sum.elim (tag P) (tag Q) (g l) = c
  law : ∀ j v, action F P Q j v ∘ g = atString F k τ c b j (v ∘ g)
  high : ∀ v, (block (primaryAction F P) (primaryAction F Q) ^ h) v ∘ g = 0

def group [Fintype I] (side : I → Bool) (b : Bool) := Finset.univ.filter fun i => side i = b

variable [Fintype I] {side : I → Bool} {H : I → ℕ}

theorem look (F : Type) [Field F] [Algebra K F]
    (hp : Packed h σ c (group side true) P) (hq : Packed h σ c (group side false) Q)
    (i : I) {k : ℕ} (hk : k ≤ h) :
    ∃ g : Fin k → Pts P ⊕ Pts Q, Look F P Q h (σ i) (c i) (side i) g := by
  cases he : side i with
  | true =>
    obtain ⟨g,hg⟩ := hp.read F (i := i) (by simp [group,he]) hk
    refine ⟨fun j => .inl (g j),⟨fun _ _ e => hg.inj (Sum.inl.inj e),hg.code,?_,?_⟩⟩
    · rintro (_|_|_) v
      · exact hg.sec (left v)
      · rfl
      · exact hg.prim (left v)
    · intro v
      rw [block_pow]
      exact hg.kills hk (left v)
  | false =>
    obtain ⟨g,hg⟩ := hq.read F (i := i) (by simp [group,he]) hk
    refine ⟨fun j => .inr (g j),⟨fun _ _ e => hg.inj (Sum.inr.inj e),hg.code,?_,?_⟩⟩
    · rintro (_|_|_) v
      · exact hg.sec (right v)
      · exact hg.prim (right v)
      · rfl
    · intro v
      rw [block_pow]
      exact hg.kills hk (right v)

abbrev Keys (H : I → ℕ) := Σ i, Fin (H i)
abbrev slice (i : I) : (Keys H → F) →ₗ[F] Str F (H i) :=
  LinearMap.funLeft F F (fun j => ⟨i,j⟩)

theorem simultaneous (F : Type) [Field F] [Algebra K F] (hc : Separate σ c)
    (hp : Packed h σ c (group side true) P) (hq : Packed h σ c (group side false) Q)
    (hh : ∀ i, H i ≤ h) :
    ∃ g : Keys H → Pts P ⊕ Pts Q, Function.Injective g ∧
      (∀ j v i, slice i (action F P Q j v ∘ g) =
        atString F (H i) (σ i) (c i) (side i) j (slice i (v ∘ g))) ∧
      ∀ v, (block (primaryAction F P) (primaryAction F Q) ^ h) v ∘ g = 0 := by
  choose f hf using fun i => look F hp hq i (hh i)
  refine ⟨fun k => f k.1 k.2,?_,fun j v i => (hf i).law j v,?_⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩ e
    change f i k = f j l at e
    have he := hc.inj (((hf i).code k).symm.trans ((congrArg (Sum.elim (tag P) (tag Q)) e).trans
      ((hf j).code l)))
    subst j
    exact congrArg (Sigma.mk i) ((hf i).inj e)
  · intro v
    funext ⟨i,k⟩
    exact congrFun ((hf i).high v) k

end HilbertQuarter.Branch
