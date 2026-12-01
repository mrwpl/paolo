import Negativity.DegreeCechDivisor
import Negativity.CurveNormalizationProperties
import Negativity.NormalizationChartStalk
import Negativity.CurveWeilDegree

/-! A proposed degree model for a Cartier presentation on a possibly
singular proper integral curve: pull the actual unit cocycle to the intrinsic
normalization and take its residue-weighted Weil degree there. Finiteness of
the normalization is a dependency, not a hypothesis on the final theorem. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

/-- The normalized Čech degree of a Cartier presentation restricted to an
integral proper curve. It uses the actual finite birational normalization and
the actual weighted Weil-cycle degree, and is valid when the curve is contained
in the support of the divisor. Its identification with standard line-bundle
degree, and independence from the presentation, are subsequent theorems. -/
def CartierPresentation.curveDegreeViaNormalization
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsNoetherian C] [QuasiSeparatedSpace C]
    {D : QWeilDivisor Y}
    (P : CartierPresentation D) (i : C ⟶ Y)
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    [IsFinite (normalizeMap C)] : ℚ := by
  letI : IsIntegral (normalizeScheme C) := normalizeScheme_isIntegral C
  letI : IsNoetherian (normalizeScheme C) :=
    normalizeScheme_isNoetherian_of_finite C
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_finite C sC
  exact curveWeilDegree (normalizeMap C ≫ sC)
    (P.curveCechDivisor (normalizeMap C ≫ i))

end Negativity
