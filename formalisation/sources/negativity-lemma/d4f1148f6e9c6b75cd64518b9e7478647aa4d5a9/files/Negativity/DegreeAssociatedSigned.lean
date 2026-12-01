import Negativity.DegreeAssociatedTransition
import Negativity.DegreeQMultipleIndependence

/-! The sign-correct rational-section divisor candidate for the associated
fractional-ideal sheaf `O(D)`. Its local generator is `equation⁻¹`; the
coefficient of a generic generator in a local generator is the inverse of
the project's Čech transition. The sheaf-level rank-one packaging remains
to be proved. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The local order determined by the generic inverse-equation generator
and the actual transition unit of the associated fractional-ideal sheaf. -/
def CartierPresentation.associatedRationalSectionOrderFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) : ℤ :=
  C.ord ((P.transitionPullback i (genericPoint C) y₀ (i.base c) h₀
    (P.generic_mem_chart_of_mem i c (i.base c)
      (P.mem_chart (i.base c))))⁻¹) c

/-- The order predicted by the sheaf's rational-section trivialization is opposite the previously
constructed Čech order. This follows from the actual inverse-equation
generators and the order of an inverse, with no restriction of divisor
equations to a curve contained in their support. -/
theorem CartierPresentation.associatedRationalSectionOrderFrom_eq_neg
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    P.associatedRationalSectionOrderFrom i y₀ h₀ c =
      -P.curveCechOrderFrom i y₀ h₀ c := by
  unfold associatedRationalSectionOrderFrom curveCechOrderFrom
  have hne := P.transitionPullback_ne_zero i (genericPoint C) y₀
    (i.base c) h₀
    (P.generic_mem_chart_of_mem i c (i.base c)
      (P.mem_chart (i.base c)))
  have hmul := C.ord_mul hne (inv_ne_zero hne) (x := c)
  rw [mul_inv_cancel₀ hne, schemeOrd_one] at hmul
  omega

/-- The Weil divisor determined by the generic inverse-equation transition
of the associated sheaf. Its sheaf-level interpretation remains a separate
local-freeness theorem. -/
def CartierPresentation.associatedRationalSectionDivisorFrom
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    QWeilDivisor C :=
  -P.curveCechDivisorFrom i y₀ h₀

@[simp]
theorem CartierPresentation.associatedRationalSectionDivisorFrom_apply
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (c : C) :
    ((P.associatedRationalSectionDivisorFrom i y₀ h₀ : QWeilDivisor C) :
      AlgebraicCycle C ℚ) c =
      (P.associatedRationalSectionOrderFrom i y₀ h₀ c : ℚ) := by
  simp [associatedRationalSectionDivisorFrom,
    P.associatedRationalSectionOrderFrom_eq_neg]

/-- The signed weighted degree determined by the actual transition units
of the associated fractional-ideal sheaf, on a proper curve. -/
def CartierPresentation.associatedRationalSectionDegreeFrom
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) : ℚ :=
  curveWeilDegree sC (P.associatedRationalSectionDivisorFrom i y₀ h₀)

theorem CartierPresentation.associatedRationalSectionDegreeFrom_eq_neg
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    P.associatedRationalSectionDegreeFrom i sC y₀ h₀ =
      -curveWeilDegree sC (P.curveCechDivisorFrom i y₀ h₀) := by
  exact curveWeilDegree_neg sC _

/-- The signed transition degree of `O(D)` is independent of the honest Cartier
presentation and generic inverse-equation generator on a proper normal
integral curve. -/
theorem CartierPresentation.associatedRationalSectionDegreeFrom_eq_of_sameDivisor
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (P Q : CartierPresentation D) (i : C ⟶ Y)
    (hC : Order.krullDim C = 1)
    (hnormalC : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ z₀ : Y)
    (hP₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (hQ₀ : i.base (genericPoint C) ∈ Q.chart z₀) :
    P.associatedRationalSectionDegreeFrom i sC y₀ hP₀ =
      Q.associatedRationalSectionDegreeFrom i sC z₀ hQ₀ := by
  rw [P.associatedRationalSectionDegreeFrom_eq_neg,
    Q.associatedRationalSectionDegreeFrom_eq_neg,
    P.cross_cech_degree_eq hnormalY Q i hC hnormalC sC y₀ z₀ hP₀ hQ₀]

/-- The signed transition degree scales under positive Cartier multiples,
as required for tensor-power behavior. -/
theorem CartierPresentation.nsmul_associatedRationalSectionDegreeFrom
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] {D : QWeilDivisor Y}
    (P : CartierPresentation D) (n : ℕ) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ : Y) (h₀ : i.base (genericPoint C) ∈ P.chart y₀) :
    (P.nsmul n).associatedRationalSectionDegreeFrom i sC y₀ h₀ =
      n • P.associatedRationalSectionDegreeFrom i sC y₀ h₀ := by
  change curveWeilDegree sC
      (-(P.nsmul n).curveCechDivisorFrom i y₀ h₀) =
    n • curveWeilDegree sC (-P.curveCechDivisorFrom i y₀ h₀)
  rw [curveWeilDegree_neg, curveWeilDegree_neg,
    P.nsmul_curveCechDegreeFrom, smul_neg]

/-- Independence of the positive Cartier index and presentation for the
signed, line-bundle-oriented rational degree. -/
theorem qCartier_associatedDegree_ratio_independent
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor Y}
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (P : CartierPresentation (n • D))
    (Q : CartierPresentation (m • D))
    (i : C ⟶ Y)
    (hC : Order.krullDim C = 1)
    (hnormalC : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (y₀ z₀ : Y)
    (hP₀ : i.base (genericPoint C) ∈ P.chart y₀)
    (hQ₀ : i.base (genericPoint C) ∈ Q.chart z₀) :
    P.associatedRationalSectionDegreeFrom i sC y₀ hP₀ / (n : ℚ) =
      Q.associatedRationalSectionDegreeFrom i sC z₀ hQ₀ / (m : ℚ) := by
  rw [P.associatedRationalSectionDegreeFrom_eq_neg,
    Q.associatedRationalSectionDegreeFrom_eq_neg,
    neg_div, neg_div]
  exact congrArg Neg.neg
    (qCartier_curveCechDegree_ratio_independent hnormalY n m hn hm
      P Q i hC hnormalC sC y₀ z₀ hP₀ hQ₀)

end Negativity
