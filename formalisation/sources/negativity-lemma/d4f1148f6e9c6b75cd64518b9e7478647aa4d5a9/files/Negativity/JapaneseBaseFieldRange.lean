import Mathlib.RingTheory.Localization.FractionRing

/-! Propagating range membership from a domain to its fraction field. -/

noncomputable section

namespace Negativity

universe u v w z y

/-- For a map of fields over a domain, if every base-domain element maps
into the range of another field map, then every element of the base
fraction field does too. -/
theorem fractionBase_image_mem_fieldRange
    (R : Type u) (F : Type v) (L : Type w) (E : Type z) (E' : Type y)
    [CommRing R] [IsDomain R]
    [Field F] [Field L] [Field E] [Field E']
    [Algebra R F] [IsFractionRing R F]
    [Algebra F L] [Algebra R L] [IsScalarTower R F L]
    [Algebra R E]
    (f : L →ₐ[R] E) (g : E' →+* E)
    (hbase : ∀ r : R, algebraMap R E r ∈ g.fieldRange) :
    ∀ a : F, f (algebraMap F L a) ∈ g.fieldRange := by
  intro a
  obtain ⟨r, s, hs, ha⟩ := IsFractionRing.div_surjective R a
  rw [← ha, map_div₀,
    ← IsScalarTower.algebraMap_apply R F L,
    ← IsScalarTower.algebraMap_apply R F L,
    map_div₀, f.commutes, f.commutes]
  exact div_mem (hbase r) (hbase s)

end Negativity
