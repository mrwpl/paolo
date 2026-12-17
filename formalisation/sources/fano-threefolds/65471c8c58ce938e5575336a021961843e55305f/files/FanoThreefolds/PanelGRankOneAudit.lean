import FanoThreefolds

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG FanoThreefolds.PanelG.Audit

universe u

#check rankOneReductionStatement_proved.{u}
example : RankOneReductionStatement.{u} := rankOneReductionStatement_proved
example : ExpandedRankOneReduction.{u} := rankOneReductionStatement_proved

#check rankOneHighIndexRecognitionStatement_proved.{u}
example : RankOneHighIndexRecognitionStatement.{u} := rankOneHighIndexRecognitionStatement_proved
example : ExpandedRankOneHighIndexRecognition.{u} := rankOneHighIndexRecognitionStatement_proved

#check rankOneHighIndexPackage_proved.{u}
example : RankOneHighIndexPackage.{u} := rankOneHighIndexPackage_proved
example : ExpandedRankOneHighIndexPackage.{u} := rankOneHighIndexPackage_proved

example : ExpandedProjectiveThreeSpaceInvariantsStatement.{u} := rankOneHighIndexPackage_proved.2.1
example : ExpandedProjectiveThreeSpaceExistenceStatement.{u} := rankOneHighIndexPackage_proved.2.2.1
example : ExpandedSmoothQuadricThreefoldStatement.{u} := rankOneHighIndexPackage_proved.2.2.2.1
example : ExpandedSmoothQuadricThreefoldExistenceStatement.{u} := rankOneHighIndexPackage_proved.2.2.2.2

example {K : Type u} [Field K] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [Smooth f]
    (L : Y.Modules) (presentation : ExpandedHasPolarizedQuadricThreefold f L) :
    ∃ Q : polyGrading K 4 2, (Q : MvPolynomial (Fin 5) K) ≠ 0 ∧
      let D := ExpandedQuadricThreefoldIdeal K Q
      Smooth (D.subschemeι ≫ projToSpecCoeff K 4) ∧
      ∃ e : Y ≅ D.subscheme, e.hom ≫ D.subschemeι ≫ projToSpecCoeff K 4 = f ∧
        Nonempty ((Scheme.Modules.pullback (e.hom ≫ D.subschemeι)).obj
          (twistingSheaf (polyGrading K 4) 1) ≅ L) :=
  polarizedQuadricModel_of_presentation f L presentation

#print axioms FanoThreefolds.PanelG.threefoldAnticanonicalInvertible
#print axioms FanoThreefolds.PanelG.rankOneReductionStatement_proved
#print axioms FanoThreefolds.PanelG.polarizedQuadricModel_of_presentation
#print axioms FanoThreefolds.PanelG.rankOneHighIndexRecognitionStatement_proved
#print axioms FanoThreefolds.PanelG.rankOneHighIndexPackage_proved
