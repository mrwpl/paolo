import Mathlib.Algebra.Field.Subfield.Basic

/-! Factoring a field map through another field map's image. -/

noncomputable section

namespace Negativity

universe u v w

/-- If the image of a field homomorphism lies in the image of another,
it factors through the latter. -/
def factorFieldHomOfRange
    (L : Type u) (E' : Type v) (E : Type w)
    [Field L] [Field E'] [Field E]
    (f : L →+* E) (g : E' →+* E)
    (h : ∀ x, f x ∈ g.fieldRange) : L →+* E' :=
  let f' : L →+* g.fieldRange :=
    f.codRestrict g.fieldRange.toSubring h
  g.rangeRestrictFieldEquiv.symm.toRingHom.comp f'

/-- The factorization has the required composite. -/
theorem factorFieldHomOfRange_comp
    (L : Type u) (E' : Type v) (E : Type w)
    [Field L] [Field E'] [Field E]
    (f : L →+* E) (g : E' →+* E)
    (h : ∀ x, f x ∈ g.fieldRange) (x : L) :
    g (factorFieldHomOfRange L E' E f g h x) = f x := by
  exact g.rangeRestrictFieldEquiv_apply_symm_apply ⟨f x, h x⟩

end Negativity
