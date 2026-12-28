import RingPoints
import GlueAtlas
import AffineTest

/-!
# The schemes obtained by gluing the affine Quot charts

The unrestricted scheme uses normalized commuting actions. The other
scheme imposes factorization through the nth power truncation at zero.
For any test scheme the gluing identifies two chart maps precisely when
they give the same ground-field map and polynomial submodule on sections.
-/
noncomputable section
namespace HilbertQuarter.QuotScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Overlap AffineTest

variable (K : Type) [Field K] {m e n : ℕ} (p : Bool)

abbrev patch (i : Index m e n) : Scheme.{0} := affine (R i K p)

def data {T : Scheme.{0}} (i : Index m e n) (a : T ⟶ patch K p i) :
    Value K (global T) m e :=
  Overlap.image i (hom _ T a)

theorem data_injective {T : Scheme.{0}} (i : Index m e n) :
    Function.Injective (data K p (T := T) i) :=
  (image_injective i).comp (hom (R i K p) T).injective

theorem data_stable {T S : Scheme.{0}} {i j : Index m e n}
    (a : T ⟶ patch K p i) (b : T ⟶ patch K p j) (h : data K p i a = data K p j b)
    (g : S ⟶ T) : data K p i (g ≫ a) = data K p j (g ≫ b) := by
  unfold data at *
  rw [hom_pre,hom_pre,image_comp,image_comp,h]

theorem meets {T : Scheme.{0}} (i j : Index m e n) (a : T ⟶ patch K p i) :
    (∃ b : T ⟶ patch K p j, data K p i a = data K p j b) ↔
    ∃ z : T ⟶ basic (det i j K p), z ≫ inclusion (det i j K p) = a := by
  rw [← mem_basic,overlap_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨hom _ T b,hb⟩
  · rintro ⟨g,hg⟩
    refine ⟨(hom _ T).symm g,?_⟩
    rw [data,data,Equiv.apply_symm_apply,hg]

abbrev atlas (m e n : ℕ) : OpenAtlas.{0} where
  I := Index m e n
  U := patch K p
  value T := Value K (global T) m e
  point := data K p
  injective := data_injective K p
  stable := data_stable K p
  V i j := basic (det i j K p)
  ι i j := inclusion (det i j K p)
  isOpen i j := inclusion_open (det i j K p)
  other i j := (meets K p i j _).mpr ⟨𝟙 _,Category.id_comp _⟩
  lift {_ i j} a b h := (meets K p i j a).mp ⟨b,h⟩

/-- The unrestricted or truncated scheme on affine space of dimension
m+1 for rank e and length n. -/
def scheme (m e n : ℕ) : Scheme.{0} := (atlas K p m e n).glue.glued

def ι (i : Index m e n) : patch K p i ⟶ scheme K p m e n :=
  (atlas K p m e n).glue.ι i

instance patch_open (i : Index m e n) : IsOpenImmersion (ι K p i) :=
  (atlas K p m e n).glue.ι_isOpenImmersion i

theorem covered (x : scheme K p m e n) :
    ∃ (i : Index m e n) (y : patch K p i), ι K p i y = x :=
  (atlas K p m e n).glue.ι_jointly_surjective x

theorem equal_iff {T : Scheme.{0}} (i j : Index m e n)
    (a : T ⟶ patch K p i) (b : T ⟶ patch K p j) :
    a ≫ ι K p i = b ≫ ι K p j ↔ data K p i a = data K p j b :=
  (atlas K p m e n).glue_iff i j a b

theorem dim_eq (m e n : ℕ) :
    topologicalKrullDim (scheme K p m e n) = Atlas.dimension K m e n p := by
  refine ((atlas K p m e n).dim_glue).trans ?_
  apply le_antisymm
  · apply iSup_le
    intro i
    have hd : topologicalKrullDim (patch K p i) = ringKrullDim (R i K p) :=
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    exact hd.le.trans (le_iSup₂_of_le i.L i.h le_rfl)
  · refine iSup_le fun L => iSup_le fun h => ?_
    refine le_iSup_of_le (⟨L,h⟩ : Index m e n) ?_
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).ge

theorem bound (m e n : ℕ) :
    topologicalKrullDim (scheme K p m e n) ≤ ↑((e+(m+1)*n)*n) := by
  rw [dim_eq]
  exact Atlas.bound

open Lower in
theorem uniform_lower (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ∃ C, ∀ e n : ℕ, 0 < e → C * e ≤ n → ∃ d : ℕ,
      e^2 * (fac (m+1)*n)^(2*m) * k^(2*m*(m+1)) ≤
        (4*(fac m)^2*d)^(m+1) * (k+1)^(2*m*(m+1)) ∧
      ∀ (K : Type) [Field K] [Infinite K] (p : Bool),
        ↑d ≤ topologicalKrullDim (scheme K p m e n) := by
  simp_rw [dim_eq]
  exact Atlas.uniform_lower m hm k

end HilbertQuarter.QuotScheme
