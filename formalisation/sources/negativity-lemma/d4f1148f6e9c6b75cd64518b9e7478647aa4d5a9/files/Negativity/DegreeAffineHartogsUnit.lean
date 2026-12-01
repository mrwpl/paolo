import Negativity.DegreeAffineOrderBridge
import Negativity.DegreeKrullIntersection
import Negativity.CartierPresentation

/-! The affine Hartogs unit criterion needed for Cartier-to-Weil
injectivity: a rational ratio with no codimension-one zero or pole on a
normal affine chart is an actual unit of that chart's coordinate ring. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem affine_order_zero_gives_regular_unit
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a b : Γ(Y, U)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hord : ∀ z : Y, ∀ hzU : z ∈ U, coheight z = 1 →
      Y.ord (Y.germToFunctionField U a /
        Y.germToFunctionField U b) z = 0) :
    ∃ v : Γ(Y, U)ˣ,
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
  obtain ⟨v, hv⟩ := normalDomain_unit_ratio_of_height_one_localizations
    a b ha hb
    (fun P _ hP =>
      (affine_order_zero_gives_height_one_divisibility
        hnormal U hU a b ha hb hord P hP).1)
    (fun P _ hP =>
      (affine_order_zero_gives_height_one_divisibility
        hnormal U hU a b ha hb hord P hP).2)
  refine ⟨v, ?_⟩
  change algebraMap R K a / algebraMap R K b = algebraMap R K v
  have hbn : algebraMap R K b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb
  rw [hv, map_mul, mul_div_cancel_right₀ _ hbn]

/-- Local form: every point of that affine chart has a genuine regular
unit representing the ratio, including points of codimension at least two. -/
theorem affine_order_zero_isRegularUnitAt
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a b : Γ(Y, U)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hord : ∀ z : Y, ∀ hzU : z ∈ U, coheight z = 1 →
      Y.ord (Y.germToFunctionField U a /
        Y.germToFunctionField U b) z = 0)
    (x : Y) (hx : x ∈ U) :
    IsRegularUnitAt
      (Y.germToFunctionField U a / Y.germToFunctionField U b) x := by
  obtain ⟨v, hv⟩ :=
    affine_order_zero_gives_regular_unit hnormal U hU a b ha hb hord
  exact ⟨U, hx, v, v.isUnit, hv.symm⟩

end Negativity
