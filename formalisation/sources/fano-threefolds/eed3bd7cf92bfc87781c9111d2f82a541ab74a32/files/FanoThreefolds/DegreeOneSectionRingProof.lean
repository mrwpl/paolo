import FanoThreefolds.DegreeOneSectionRingTarget
import FanoThreefolds.DegreeOneSectionRingBridge
import FanoThreefolds.DegreeOneRegularPairProof
import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u

namespace FanoThreefolds.PanelB.DegreeOne

open FanoThreefolds.DegreeOneResume
open AlgebraicGeometry.GenusOne (gradingK)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
  FanoThreefolds.recognitionDivisorInvertible

private theorem rank_degree_zero {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] :
    Module.finrank k (gradingK L k 0) = 1 :=
  (gradingRank_eq_integralPowerRank L 0).trans
    ((finrank_cohomologyOverField_eq_of_iso k _ (Stacks.Ample.tensorPowModuleZeroIso X L) 0).trans
      (recognitionConstantRank (X ↘ Spec (.of k))))

/-- Assemble the actual two-cut section-ring restrictions under the original hypotheses. -/
theorem sectionRingStatement_proved : SectionRingStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample square cube
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper s)
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have squareSheaf := square.map (fun e => e ≪≫ Stacks.TensorSheafSpellingIso.monoidalTensorIso X H H)
  obtain ⟨t, ht, reg, integralD, z, hz, regZ, liftZ, integralC, dimC, constants, genusOne, degree⟩ :=
    exists_degreeOne_integral_regular_pair s hd H ample squareSheaf cube
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : D.subscheme.Over (Spec (.of k)) := ⟨i ≫ s⟩
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  letI : IsIntegral D.subscheme := integralD
  letI properD : IsProper (D.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (D.subschemeι ≫ s))
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let N := (Scheme.Modules.pullback j).obj G
  letI : C.subscheme.Over (Spec (.of k)) := ⟨j ≫ i ≫ s⟩
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI : IsIntegral C.subscheme := integralC
  letI properC : IsProper (C.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (C.subschemeι ≫ (D.subscheme ↘ Spec (.of k))))
  have zeroD := @rank_degree_zero k _ _ D.subscheme _ properD integralD G _
  have zeroC := @rank_degree_zero k _ _ C.subscheme _ properC integralC N _
  have vanish (n : ℤ) (q : ℕ) (hq : q ≠ 0) (hq' : q ≠ 3) :=
    indexTwoIntermediateCohomology s hd H ample squareSheaf n q hq hq'
  refine ⟨t, ht, reg, integralD, z, hz, regZ, liftZ, integralC, dimC, constants, genusOne, degree,
    exactCartierSectionRestriction H t reg (fun n => vanish n 1 (by decide) (by decide))
      (rank_degree_zero H) zeroD, ?_⟩
  exact exactCartierSectionRestriction G z regZ (fun n => regularPowerCutCohomologyZero s H t reg n 1
    (vanish n 1 (by decide) (by decide)) (vanish (n-1) 2 (by decide) (by decide)))
    zeroD zeroC

end FanoThreefolds.PanelB.DegreeOne
