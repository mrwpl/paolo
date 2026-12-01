import Negativity.FiniteMapDegreeSemanticDedekindFiber
import Negativity.CurveAffineDimension
import Negativity.DegreeAffineNormal

/-! An affine open of a normal Noetherian integral curve has a Dedekind
coordinate ring. This is the ordinary target algebra for finite-map
fiber-length formulas; no principal ideal assumption is imposed. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem normalCurve_affineOpen_sections_isDedekindDomain
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsDedekindDomain Γ(C, U) := by
  let R := Γ(C, U)
  haveI : IsDomain R := inferInstance
  haveI : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : IsIntegrallyClosed R :=
    affineOpen_sections_integrallyClosed hnormal U hU
  haveI : Ring.KrullDimLE 1 R :=
    affineOpen_krullDimLE_one C hC U hU
  haveI : Ring.DimensionLEOne R := {
    maximalOfPrime := by
      intro p hp hprime
      exact hprime.isMaximal_of_ne_bot hp }
  exact (isDedekindDomain_iff R (FractionRing R)).2
    ⟨inferInstance, inferInstance, inferInstance,
      (isIntegrallyClosed_iff (FractionRing R)).mp inferInstance⟩

end Negativity
