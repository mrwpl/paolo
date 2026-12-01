import Negativity.NormalizationFiniteGenericField

/-! A field isomorphism between an integral scheme and its intrinsic
normalization, without retaining an affine-chart choice in the interface. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- Every nonempty scheme has a nonempty affine open. -/
theorem exists_nonempty_affineOpen
    (C : Scheme.{u}) [Nonempty C] :
    ∃ U : C.Opens, IsAffineOpen U ∧ Nonempty U := by
  let x : C := Classical.choice inferInstance
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, ⟨⟨x, hxU⟩⟩⟩

/-- The intrinsic normalization has the same function field as the integral
scheme, over any field and without an affine-chart parameter. -/
def normalizeFunctionFieldEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C] :
    letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
    (normalizeScheme C).functionField ≃+* C.functionField := by
  let U := Classical.choose (exists_nonempty_affineOpen C)
  have hU : IsAffineOpen U := (Classical.choose_spec (exists_nonempty_affineOpen C)).1
  letI : Nonempty U := (Classical.choose_spec (exists_nonempty_affineOpen C)).2
  exact normalizeFunctionFieldEquiv_of_affineOpen C U hU

end Negativity
