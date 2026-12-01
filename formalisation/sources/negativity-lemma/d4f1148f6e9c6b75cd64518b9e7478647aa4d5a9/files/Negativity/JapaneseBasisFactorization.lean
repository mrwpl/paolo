import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-! Extending field-map range membership from a basis to a finite field
extension. -/

noncomputable section

namespace Negativity

universe u v w z y

/-- If a field map's images of the base field and of a basis lie in the
range of another field map, then the whole finite-dimensional source field
maps into that range. -/
theorem ringHom_fieldRange_contains_of_basis
    (F : Type u) (L : Type v) (E : Type w) (E' : Type z)
    [Field F] [Field L] [Field E] [Field E'] [Algebra F L]
    {ι : Type y} [Fintype ι]
    (f : L →+* E) (g : E' →+* E)
    (b : Module.Basis ι F L)
    (hbase : ∀ a : F, f (algebraMap F L a) ∈ g.fieldRange)
    (hbasis : ∀ i, f (b i) ∈ g.fieldRange) :
    ∀ x : L, f x ∈ g.fieldRange := by
  intro x
  rw [← b.sum_repr x, map_sum]
  apply Subfield.sum_mem
  intro i hi
  rw [Algebra.smul_def, map_mul]
  exact mul_mem (hbase (b.repr x i)) (hbasis i)

end Negativity
