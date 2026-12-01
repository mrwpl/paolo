import Negativity.ProjectivitySemanticAffineOrder
import Negativity.DegreeKrullIntersection
import Negativity.DegreeAffineNormal

/-! The one-sided Hartogs extension: a rational function with no poles at
height-one points of a normal affine chart is an actual chart section. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem affine_order_nonneg_gives_regular_section
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a b : Γ(Y, U)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hord : ∀ z : Y, ∀ hzU : z ∈ U, coheight z = 1 →
      0 ≤ Y.ord (Y.germToFunctionField U a /
        Y.germToFunctionField U b) z) :
    ∃ v : Γ(Y, U),
      Y.germToFunctionField U a /
        Y.germToFunctionField U b = Y.germToFunctionField U v := by
  let R := Γ(Y, U)
  let K := Y.functionField
  haveI : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  haveI : IsDomain R := inferInstance
  haveI : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI : IsIntegrallyClosed R :=
    affineOpen_sections_integrallyClosed hnormal U hU
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp
    (normalDomain_mem_principal_of_height_one_localizations a b hb
      (fun P _ hP =>
        affine_order_nonneg_gives_height_one_divisibility
          hnormal U hU a b ha hb hord P hP))
  refine ⟨v, ?_⟩
  change algebraMap R K a / algebraMap R K b = algebraMap R K v
  have hbn : algebraMap R K b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb
  rw [← hv, map_mul, mul_div_cancel_right₀ _ hbn]

end Negativity
