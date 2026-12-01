import Negativity.DegreeSemanticIdentity
import Negativity.DegreePresentationComparison

/-! On a proper normal curve, the signed associated-sheaf transition
degree agrees with the ordinary weighted degree of the represented Weil
divisor. The discrepancy for a fixed generic trivialization is principal. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem CartierPresentation.associatedOrder_id_eq_localOrder_sub_genericOrder
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (y₀ : C) (h₀ : genericPoint C ∈ P.chart y₀) (c : C) :
    P.associatedRationalSectionOrderFrom (𝟙 C) y₀ h₀ c =
      C.ord (P.equation c) c - C.ord (P.equation y₀) c := by
  calc
    P.associatedRationalSectionOrderFrom (𝟙 C) y₀ h₀ c =
        -P.curveCechOrderFrom (𝟙 C) y₀ h₀ c :=
      P.associatedRationalSectionOrderFrom_eq_neg (𝟙 C) y₀ h₀ c
    _ = -C.ord (P.equation y₀ / P.equation c) c := by
      change -C.ord (P.transitionPullback (𝟙 C) (genericPoint C)
        y₀ c h₀ (P.generic_mem_chart_of_mem (𝟙 C) c c (P.mem_chart c))) c = _
      exact congrArg (fun t => -C.ord t c)
        (P.transitionPullback_id (genericPoint C) y₀ c h₀
          (P.generic_mem_chart_of_mem (𝟙 C) c c (P.mem_chart c)))
    _ = C.ord (P.equation c) c - C.ord (P.equation y₀) c := by
      rw [schemeOrd_div C _ _ (P.equation_ne_zero y₀)
        (P.equation_ne_zero c) c]
      omega

/-- The local equation of `D` differs from the divisor of the chosen
inverse-equation generator by the principal divisor of its generic chart
equation. This is the usual rational-section divisor formula for `O(D)`. -/
theorem CartierPresentation.associatedDivisor_id_add_principal_eq
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (y₀ : C) (h₀ : genericPoint C ∈ P.chart y₀) :
    P.associatedRationalSectionDivisorFrom (𝟙 C) y₀ h₀ +
      principalQWeilDivisor C (P.equation y₀) = D := by
  ext c
  have hlocal := P.order_eq c c (P.mem_chart c)
  have horder := P.associatedOrder_id_eq_localOrder_sub_genericOrder y₀ h₀ c
  have hsection := P.associatedRationalSectionDivisorFrom_apply (𝟙 C) y₀ h₀ c
  have hprincipal := principalQWeilDivisor_apply C (P.equation y₀) c
  simp only [AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply] at *
  rw [hsection, hprincipal, horder]
  rw [hlocal]
  simp

/-- For a proper normal integral curve, the signed degree computed from
actual `O(D)` generator changes is precisely the ordinary weighted Weil
degree of `D`, independent of the generic trivialization. -/
theorem CartierPresentation.associatedDegree_id_eq_weilDegree
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ : C) (h₀ : genericPoint C ∈ P.chart y₀) :
    P.associatedRationalSectionDegreeFrom (𝟙 C) sC y₀ h₀ =
      curveWeilDegree sC D := by
  have hdiv := P.associatedDivisor_id_add_principal_eq y₀ h₀
  have hdeg := congrArg (curveWeilDegree sC) hdiv
  rw [curveWeilDegree_add] at hdeg
  change P.associatedRationalSectionDegreeFrom (𝟙 C) sC y₀ h₀ +
    principalCurveDegree sC (P.equation y₀) = curveWeilDegree sC D at hdeg
  rw [principalCurveDegree_normal C hC hnormal sC] at hdeg
  simpa using hdeg

end Negativity
