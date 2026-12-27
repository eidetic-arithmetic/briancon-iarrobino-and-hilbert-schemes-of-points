import Transfer
namespace HilbertQuarter.PolynomialMap
open Chart Dimension
variable {K I J : Type} [Lean.Grind.Field K]

def applyMap (p : J → Form K I) (x : I → K) (j : J) := (p j).atPt x

def substForm (p : J → Form K I) : Form K J → Form K I
| .x j => p j
| .c a => .c a
| .add u v => .add (substForm p u) (substForm p v)
| .mul u v => .mul (substForm p u) (substForm p v)

theorem eval_sub (p : J → Form K I) (q : Form K J) (x : I → K) :
    (substForm p q).atPt x = q.atPt (applyMap p x) := by
  induction q <;> simp_all [substForm,Form.atPt,applyMap]

/-- Strict dimension chains transfer along a polynomial map with a
polynomial left inverse on the source locus. -/
theorem transport {V : (I → K) → Prop} {W : (J → K) → Prop}
    (p : J → Form K I) (q : I → Form K J)
    (maps : ∀ x, V x → W (applyMap p x))
    (back : ∀ x, V x → applyMap q (applyMap p x) = x)
    {d} (h : chain (basic V) d) : chain (basic W) d := by
  classical
  obtain ⟨C,hC,step⟩ := h
  let f := fun x : Subtype V => (⟨applyMap p x.val,maps _ x.property⟩ : Subtype W)
  let D := fun i (y : Subtype W) => ∃ x, C i x ∧ f x = y
  have pull (U) (hu : basic W U) : basic V (fun x => U (f x)) := by
    obtain ⟨a,ha⟩ := hu
    exact ⟨substForm p a,fun x => by rw [eval_sub]; exact ha (f x)⟩
  apply by_images _ _ D
  · intro i hi
    obtain ⟨⟨x,hx⟩,irr⟩ := (hC i hi).2
    refine ⟨⟨f x,x,hx,rfl⟩,?_⟩
    rintro U Z hu hz ⟨_,⟨a,ha,rfl⟩,ua⟩ ⟨_,⟨b,hb,rfl⟩,zb⟩
    obtain ⟨c,hc,uc,zc⟩ := irr _ _ (pull U hu) (pull Z hz) ⟨a,ha,ua⟩ ⟨b,hb,zb⟩
    exact ⟨_,⟨c,hc,rfl⟩,uc,zc⟩
  · rintro i hi _ ⟨x,hx,rfl⟩
    exact ⟨x,(step i hi).1 x hx,rfl⟩
  · intro i hi
    obtain ⟨x,hx,hn⟩ := (step i hi).2
    have miss : ¬ closure (basic V) (C i) x := fun hc => hn ((hC i (by omega)).1 x hc)
    unfold closure at miss
    simp only [Classical.not_forall] at miss
    obtain ⟨U,⟨a,ha⟩,ux,no⟩ := miss
    have proj (z : Subtype V) : (substForm q a).atPt (f z).val = a.atPt z.val := by
      rw [eval_sub,show (f z).val = applyMap p z.val from rfl,back _ z.property]
    refine ⟨fun y => (substForm q a).atPt y.val ≠ 0,⟨_,fun _ => Iff.rfl⟩,
      ⟨f x,⟨x,hx,rfl⟩,by dsimp only; rw [proj]; exact (ha x).mp ux⟩,?_⟩
    rintro ⟨_,⟨z,hz,rfl⟩,uz⟩
    rw [proj] at uz
    exact no ⟨z,hz,(ha z).mpr uz⟩
end HilbertQuarter.PolynomialMap
