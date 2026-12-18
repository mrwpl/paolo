import DelPezzo.CubicLinesEmbedding
import DelPezzo.CubicLinesExceptionalCurves
import DelPezzo.CubicLinesHypersurface
import DelPezzo.CubicLinesPresentation

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo

/-- Every smooth embedded cubic surface over the original field contains exactly
twenty-seven distinct projective linear subschemes. -/
theorem twentySevenLinesStatement_proved : TwentySevenLinesStatement.{u} := by
  intro k _ _ _ X j _ F hF hj hs
  let J := CubicLines.equationIdeal k F
  let i := J.subschemeι
  let s := i ≫ projToSpecCoeff k 3
  have smooth : Smooth s := CubicLines.smooth_zeroScheme_of_presentation j F hj hs
  obtain ⟨hX, ample, square, polarisation⟩ :=
    CubicLines.smoothCubicEquation_geometry k F hF smooth
  obtain ⟨primes⟩ := CubicLines.fin27_equiv_exceptionalPrimes s hX ample square
  obtain ⟨lines⟩ := CubicLines.minusOneCurveEquivLinearLine i hX ample polarisation
  have images : j.ker = i.ker := hj.trans (Scheme.IdealSheafData.ker_subschemeι J).symm
  rw [images]
  exact ⟨primes.trans lines⟩

/-- In particular the lines can be exhibited as an injective family of ambient
ideal sheaves, each with a closed subscheme inclusion through the supplied cubic. -/
theorem exists_twentySeven_distinct_lines (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion j]
    (F : polyGrading k 3 3) (hF : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hj : j.ker = CubicLines.equationIdeal k F) (hs : Smooth (j ≫ projToSpecCoeff k 3)) :
    ∃ lines : Fin 27 ↪ (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData, ∀ a : Fin 27,
      CubicLines.IsLinearLine k (lines a) ∧
        ∃ l : (lines a).subscheme ⟶ X, l ≫ j = (lines a).subschemeι := by
  obtain ⟨e⟩ := twentySevenLinesStatement_proved k X j F hF hj hs
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun a =>
    ⟨(e a).property.1, (CubicLines.contained_iff_factors j (e a).val).mp (e a).property.2⟩⟩

end DelPezzo
