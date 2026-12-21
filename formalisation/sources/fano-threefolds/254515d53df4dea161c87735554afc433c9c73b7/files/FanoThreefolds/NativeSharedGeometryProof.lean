import FanoThreefolds.NativeSharedGeometryTarget
import FanoThreefolds.PanelGRegularCutProof
import FanoThreefolds.APIFanoVanishingProof
import FanoThreefolds.APIPicardComparisonProof
import FanoThreefolds.PanelGLinearProof
import FanoThreefolds.PanelEResidualSingleTieAnticanonicalMap

open AlgebraicGeometry CategoryTheory
open MMP.Mori (OneCycle NumericalCurveClasses)

universe u v w i j
namespace FanoThreefolds.PanelG.SharedGeometry

/-- Picard generation separates numerical curve classes. A proper curve of positive
degree supplies a preimage of every real number by rescaling its numerical class. -/
theorem generatorDegree_proved : GeneratorDegree.{u} := by
  intro k _ X s _ H hH C ample gen
  let f := NumericalCurveClasses.degree s H
  let z := OneCycle.numericalClass s (C.cycle ℝ)
  have hz : f z = (C.degree k H : ℝ) := OneCycle.degree_cycle ℝ H C
  have hp : 0 < C.degree k H := properCurve_degree_pos_of_ample s H C ample
  have hn : f z ≠ 0 := by
    rw [hz]
    exact_mod_cast hp.ne'
  have onto : Function.Surjective f := by
    intro y
    refine ⟨(y / f z) • z, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ y hn]
  exact ⟨⟨injective_numericalDegree_of_picardGenerator s H gen, onto⟩,
    picardNumber_one_of_ample_picardGenerator s H C ample gen⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- The common geometric interfaces, each under its own hypotheses. -/
theorem sharedGeometryStatement_proved : SharedGeometryStatement.{u,v,w,i,j} :=
  ⟨@tensorEulerPolynomialWithDegree.{u},
   @recognitionNegativeCohomology.{u},
   @genusOne_separates_of_three_le_degree.{u},
   generatorDegree_proved.{u},
   RegularCut.regularCutInterface_proved.{u},
   @RegularCut.cartierCanonical.{u},
   @RegularCut.completeIntersectionThreefold.{u},
   API20261207.fanoStructureSheafVanishingStatement_proved.{u},
   API20261208.picardComparisonStatement_proved.{u},
   linearAvoidanceStatement_proved.{u,v,w,i,j},
   @PanelE.completeMap_closed_of_degreeTwo_separation.{u},
   PanelE.generalAnticanonicalStatement_proved.{u}⟩

end FanoThreefolds.PanelG.SharedGeometry
