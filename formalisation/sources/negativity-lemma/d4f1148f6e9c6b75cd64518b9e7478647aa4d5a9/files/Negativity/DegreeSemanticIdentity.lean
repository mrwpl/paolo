import Negativity.DegreeAssociatedSigned
import Negativity.PrincipalCurveDegreeNormal

/-! On the identity map of an integral curve, pulled Cartier units have
their original rational-function value. This starts the comparison with
ordinary divisor degree on a normal curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem regularGermImage_id
    (C : Scheme.{u}) [IsIntegral C]
    (c : C) (U : C.Opens) (hc : c ∈ U) (a : Γ(C, U)) :
    regularGermImage (𝟙 C) c U hc a =
      (letI : Nonempty U := ⟨⟨c, hc⟩⟩
       C.germToFunctionField U a) := by
  letI : Nonempty U := ⟨⟨c, hc⟩⟩
  unfold regularGermImage
  simp only [Scheme.Hom.stalkMap_id]
  exact C.algebraMap_germ_eq_germToFunctionField hc a

theorem pullbackRegularUnitAt_id
    (C : Scheme.{u}) [IsIntegral C]
    (c : C) (h : C.functionField) (hh : IsRegularUnitAt h c) :
    pullbackRegularUnitAt (𝟙 C) c h hh = h := by
  obtain ⟨U, hc, a, _, ha, hv⟩ :=
    pullbackRegularUnitAt_spec (𝟙 C) c h hh
  letI : Nonempty U := ⟨⟨c, hc⟩⟩
  calc
    pullbackRegularUnitAt (𝟙 C) c h hh =
        regularGermImage (𝟙 C) c U hc a := hv
    _ = C.germToFunctionField U a := regularGermImage_id C c U hc a
    _ = h := ha

theorem CartierPresentation.transitionPullback_id
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (c y y' : C) (hy : c ∈ P.chart y) (hy' : c ∈ P.chart y') :
    P.transitionPullback (𝟙 C) c y y' hy hy' =
      P.equation y / P.equation y' := by
  unfold CartierPresentation.transitionPullback
  exact pullbackRegularUnitAt_id C c _ _

end Negativity
