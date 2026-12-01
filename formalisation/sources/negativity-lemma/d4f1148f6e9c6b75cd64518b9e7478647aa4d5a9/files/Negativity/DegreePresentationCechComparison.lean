import Negativity.DegreePullbackUnitProducts
import Negativity.DegreePresentationUniqueness
import Negativity.DegreeCechGenericDivisor

/-! Compare the pulled Čech cocycles of two genuine Cartier presentations
of one Weil divisor on a normal scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private theorem cross_ratio_identity
    {K : Type*} [Field K] (a b c d : K)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) * (b / d) = (a / c) * (c / d) := by
  field_simp

/-- The four unit transitions used to compare two Cartier cocycles satisfy
the same multiplicative identity after restriction to an integral curve. -/
theorem CartierPresentation.cross_pullback_identity
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] {D : QWeilDivisor Y}
    (hnormal : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (P Q : CartierPresentation D) (i : C ⟶ Y)
    (η : C) (y₀ y : Y) (z₀ z : Y)
    (hP₀ : i.base η ∈ P.chart y₀) (hP : i.base η ∈ P.chart y)
    (hQ₀ : i.base η ∈ Q.chart z₀) (hQ : i.base η ∈ Q.chart z) :
    P.transitionPullback i η y₀ y hP₀ hP *
      pullbackRegularUnitAt i η (P.equation y / Q.equation z)
        (P.cross_transition_of_normal hnormal Q y z (i.base η) hP hQ) =
    pullbackRegularUnitAt i η (P.equation y₀ / Q.equation z₀)
        (P.cross_transition_of_normal hnormal Q y₀ z₀ (i.base η) hP₀ hQ₀) *
      Q.transitionPullback i η z₀ z hQ₀ hQ := by
  exact pullbackRegularUnitAt_mul_eq_mul i η
    (P.equation y₀ / P.equation y)
    (P.equation y / Q.equation z)
    (P.equation y₀ / Q.equation z₀)
    (Q.equation z₀ / Q.equation z)
    (P.transition y₀ y (i.base η) hP₀ hP)
    (P.cross_transition_of_normal hnormal Q y z (i.base η) hP hQ)
    (P.cross_transition_of_normal hnormal Q y₀ z₀ (i.base η) hP₀ hQ₀)
    (Q.transition z₀ z (i.base η) hQ₀ hQ)
    (cross_ratio_identity _ _ _ _ (P.equation_ne_zero y)
      (Q.equation_ne_zero z₀) (Q.equation_ne_zero z))

/-- Two honest presentations of the same Weil divisor have pulled Čech
orders differing by the order of one fixed rational function on the curve.
The local cross ratio contributes zero order because it is an actual unit. -/
theorem CartierPresentation.cross_cech_order_on_charts
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C]
    {D : QWeilDivisor Y}
    (hnormal : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (P Q : CartierPresentation D) (i : C ⟶ Y)
    (y₀ z₀ : Y)
    (hP₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (hQ₀ : i.base (genericPoint C) ∈ Q.chart z₀)
    (c : C) (y z : Y)
    (hP : i.base c ∈ P.chart y)
    (hQ : i.base c ∈ Q.chart z) :
    C.ord (P.transitionPullback i (genericPoint C) y₀ y hP₀
        (P.generic_mem_chart_of_mem i c y hP)) c =
      C.ord (pullbackRegularUnitAt i (genericPoint C)
        (P.equation y₀ / Q.equation z₀)
        (P.cross_transition_of_normal hnormal Q y₀ z₀
          (i.base (genericPoint C)) hP₀ hQ₀)) c +
      C.ord (Q.transitionPullback i (genericPoint C) z₀ z hQ₀
        (Q.generic_mem_chart_of_mem i c z hQ)) c := by
  let η := genericPoint C
  let hPη := P.generic_mem_chart_of_mem i c y hP
  let hQη := Q.generic_mem_chart_of_mem i c z hQ
  let uη := P.cross_transition_of_normal hnormal Q y z (i.base η) hPη hQη
  let uc := P.cross_transition_of_normal hnormal Q y z (i.base c) hP hQ
  have hcross : C.ord
      (pullbackRegularUnitAt i η (P.equation y / Q.equation z) uη) c = 0 := by
    rw [pullbackRegularUnitAt_eq i η c _ uη uc]
    exact (pullbackRegularUnitAt_isRegularUnitAt i c _ uc).ord_eq_zero
  have hmulP := C.ord_mul
    (P.transitionPullback_ne_zero i η y₀ y hP₀ hPη)
    (pullbackRegularUnitAt_ne_zero i η _ uη) (x := c)
  have hmulQ := C.ord_mul
    (pullbackRegularUnitAt_ne_zero i η _
      (P.cross_transition_of_normal hnormal Q y₀ z₀ (i.base η) hP₀ hQ₀))
    (Q.transitionPullback_ne_zero i η z₀ z hQ₀ hQη) (x := c)
  rw [P.cross_pullback_identity hnormal Q i η y₀ y z₀ z hP₀ hPη hQ₀ hQη] at hmulP
  rw [hmulQ, hcross, add_zero] at hmulP
  exact hmulP.symm

/-- On an integral curve, the cocycle divisors from two Cartier
presentations of the same Weil divisor differ by an actual principal
divisor. This is the presentation-independence mechanism. -/
theorem CartierPresentation.cross_cech_divisor_eq_principal_add
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y}
    (hnormal : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (P Q : CartierPresentation D) (i : C ⟶ Y)
    (y₀ z₀ : Y)
    (hP₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (hQ₀ : i.base (genericPoint C) ∈ Q.chart z₀) :
    P.curveCechDivisorFrom i y₀ hP₀ =
      principalQWeilDivisor C
        (pullbackRegularUnitAt i (genericPoint C)
          (P.equation y₀ / Q.equation z₀)
          (P.cross_transition_of_normal hnormal Q y₀ z₀
            (i.base (genericPoint C)) hP₀ hQ₀)) +
      Q.curveCechDivisorFrom i z₀ hQ₀ := by
  ext c
  have h := P.cross_cech_order_on_charts hnormal Q i y₀ z₀ hP₀ hQ₀
    c (i.base c) (i.base c) (P.mem_chart (i.base c))
    (Q.mem_chart (i.base c))
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  simpa [P.curveCechOrderFrom_eq_on_chart i y₀ hP₀
      (i.base c) (P.mem_chart (i.base c)),
    Q.curveCechOrderFrom_eq_on_chart i z₀ hQ₀
      (i.base c) (Q.mem_chart (i.base c))] using h'

/-- The residue-weighted degree of the pulled Čech cocycle on a proper
normal curve is independent of the chosen honest Cartier presentation. -/
theorem CartierPresentation.cross_cech_degree_eq
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (P Q : CartierPresentation D) (i : C ⟶ Y)
    (hC : Order.krullDim C = 1)
    (hnormalC : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ z₀ : Y)
    (hP₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (hQ₀ : i.base (genericPoint C) ∈ Q.chart z₀) :
    curveWeilDegree sC (P.curveCechDivisorFrom i y₀ hP₀) =
      curveWeilDegree sC (Q.curveCechDivisorFrom i z₀ hQ₀) := by
  rw [P.cross_cech_divisor_eq_principal_add hnormalY Q i y₀ z₀ hP₀ hQ₀,
    curveWeilDegree_add]
  change principalCurveDegree sC _ +
    curveWeilDegree sC (Q.curveCechDivisorFrom i z₀ hQ₀) = _
  rw [principalCurveDegree_normal C hC hnormalC sC]
  simp

end Negativity
