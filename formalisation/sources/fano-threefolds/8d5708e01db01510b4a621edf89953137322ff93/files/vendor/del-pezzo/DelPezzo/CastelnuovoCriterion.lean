import DelPezzo.CastelnuovoResidualCriterion
import DelPezzo.CastelnuovoSexticSurface
import DelPezzo.CastelnuovoQuarticSurface
import DelPezzo.CastelnuovoCubicMarking

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace DelPezzo

/-- Castelnuovo's criterion for a smooth projective integral surface over its
original algebraically closed characteristic-zero field. -/
theorem castelnuovoCriterionStatement_proved : CastelnuovoCriterionStatement.{u} := by
  apply castelnuovoCriterion_iff_primitiveLowDegree.mpr
  intro k _ _ _ A hm K hK hres
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  have lower : 1 ≤ A.divisorPair K K := hres.1
  have upper : A.divisorPair K K ≤ 3 := hres.2.1
  have degree : A.divisorPair K K = 1 ∨ A.divisorPair K K = 2 ∨ A.divisorPair K K = 3 := by omega
  have curve : A.HasCanonicalNegativeSmoothRationalPrime K := by
    rcases degree with d | d | d
    · exact A.hasCanonicalNegativeSmoothRationalPrime_of_square_eq_one hm K hK d
    · exact A.hasCanonicalNegativeSmoothRationalPrime_of_square_eq_two hm K hK d
    · exact A.hasCanonicalNegativeSmoothRationalPrime_of_square_eq_three hm K hK d
  obtain ⟨C, _, square, rational⟩ := curve
  exact A.birationalOver_plane_of_smoothRationalPrime K hK C rational square

/-- Every del Pezzo surface in the approved hypotheses is birational over its
ground field to the polynomial projective plane. -/
theorem rationalityStatement_proved : RationalityStatement.{u} :=
  rationality_of_castelnuovoCriterion castelnuovoCriterionStatement_proved

end DelPezzo
