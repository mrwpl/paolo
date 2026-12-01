import Negativity.NormalizationFiniteDimension
import Negativity.NormalizationFiniteSurjective

/-! Exact dimension of the intrinsic normalization of an integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

attribute [local instance] specializationOrder

/-- A dominant morphism of integral schemes maps the generic point to the
generic point. -/
theorem dominant_map_genericPoint
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  convert (genericPoint_spec X).image f.continuous
  simpa using f.denseRange.closure_range.symm

/-- The intrinsic normalization of a one-dimensional integral scheme is
again one-dimensional. -/
theorem normalizeScheme_krullDim_eq_one
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (hC : Order.krullDim C = 1) :
    Order.krullDim (normalizeScheme C) = 1 := by
  let N := normalizeScheme C
  let f := normalizeMap C
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  have hgen : f (genericPoint N) = genericPoint C := dominant_map_genericPoint f
  obtain ⟨x, y, hxy⟩ := (Order.one_le_krullDim_iff).mp (show 1 ≤ Order.krullDim C by rw [hC])
  have hxne : x ≠ genericPoint C := by
    intro hx
    have hxlt : x < genericPoint C := lt_of_lt_of_le hxy (le_top : y ≤ genericPoint C)
    exact (ne_of_lt hxlt) hx
  obtain ⟨x', hx'⟩ := f.surjective x
  have hx'ne : x' ≠ genericPoint N := by
    intro h
    apply hxne
    rw [← hx', h, hgen]
  have hx'lt : x' < genericPoint N :=
    lt_of_le_of_ne (le_top : x' ≤ genericPoint N) hx'ne
  apply le_antisymm (normalizeScheme_krullDim_le_one C hC)
  exact (Order.one_le_krullDim_iff).mpr ⟨x', genericPoint N, hx'lt⟩

end Negativity
