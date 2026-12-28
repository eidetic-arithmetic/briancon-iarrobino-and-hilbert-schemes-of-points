import Padding

/-!
# Cutting a padded branch back to the prescribed truncation
-/
noncomputable section
namespace HilbertQuarter.Branch
open Module Join
variable {K F I : Type} [Field K] [Field F] [Algebra K F]
  {σ : I → Slope} {c : I → K} {h : ℕ} {P : List (Ray K)}

def tag : (P : List (Ray K)) → Pts P → K
  | [], i => i.elim
  | r :: P, i => Sum.elim (fun _ => r.c) (tag P) i

structure Reads (F : Type) [Field F] [Algebra K F] (P : List (Ray K))
    (τ : Slope) (c : K) {k : ℕ} (g : Fin k → Pts P) : Prop where
  inj : Function.Injective g
  code : ∀ l, tag P (g l) = c
  prim : ∀ v, primaryAction F P v ∘ g = scaled k τ.a (algebraMap K F c) (v ∘ g)
  sec : ∀ v, secondary F P v ∘ g = shift k τ.d (v ∘ g)

theorem read_ray (F : Type) [Field F] [Algebra K F] {r : Ray K} (hr : r ∈ P)
    {k : ℕ} (hk : k ≤ r.len) :
    ∃ g : Fin k → Pts P, Reads F P r.slope r.c g := by
  induction P with
  | nil => exact (List.not_mem_nil hr).elim
  | cons s P ih =>
    rcases List.mem_cons.mp hr with rfl | hr'
    · refine ⟨fun j => Sum.inl (Fin.castLE hk j),⟨?_,fun _ => rfl,?_,?_⟩⟩
      · intro i j h
        exact Fin.ext (congrArg (@Fin.val r.len) (Sum.inl.inj h))
      · intro v
        ext j
        change scaled r.len r.a (algebraMap K F r.c) (left v) (Fin.castLE hk j) =
          scaled k r.a (algebraMap K F r.c) _ j
        simp only [scaled,LinearMap.smul_apply,Pi.smul_apply,shift_apply,Fin.val_castLE]
        split <;> rfl
      · intro v
        ext j
        change shift r.len r.d (left v) (Fin.castLE hk j) = shift k r.d _ j
        simp only [shift_apply,Fin.val_castLE]
        split <;> rfl
    obtain ⟨g,hg⟩ := ih hr'
    exact ⟨fun j => Sum.inr (g j),⟨fun _ _ h => hg.inj (Sum.inr.inj h),hg.code,
      fun v => hg.prim (right v),fun v => hg.sec (right v)⟩⟩

theorem Packed.read (F : Type) [Field F] [Algebra K F] {s : Finset I}
    (hp : Packed h σ c s P) {i : I} (hi : i ∈ s) {k : ℕ} (hk : k ≤ h) :
    ∃ g : Fin k → Pts P, Reads F P (σ i) (c i) g := by
  obtain ⟨r,hr,he,hc⟩ := hp.locate _ hi
  rw [← he,← hc]
  exact read_ray F hr ((hk.trans (Nat.le_succ _)).trans
    ((hp.ready.1 _ hr).trans (Nat.le_mul_of_pos_right _ r.ha)))

theorem Reads.kills {τ : Slope} {z : K} {k : ℕ} {g : Fin k → Pts P}
    (hr : Reads F P τ z g) (hk : k ≤ h) (v : Ambient F P) :
    (primaryAction F P ^ h) v ∘ g = 0 := by
  have he (m : ℕ) : (primaryAction F P ^ m) v ∘ g =
      (scaled k τ.a (algebraMap K F z) ^ m) (v ∘ g) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ',pow_succ' (scaled ..),mul_apply_eq_comp,hr.prim,ih]; rfl
  rw [he,nil (hk.trans (Nat.le_mul_of_pos_right _ τ.ha))]
  rfl

end HilbertQuarter.Branch
