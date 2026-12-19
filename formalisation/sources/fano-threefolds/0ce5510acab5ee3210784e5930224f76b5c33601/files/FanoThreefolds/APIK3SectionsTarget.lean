import FanoThreefolds.PanelGRankOneTarget
import FanoThreefolds.RecognitionSectionsMember
import Mathlib.RingTheory.Regular.RegularSequence
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.SectionRingData

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open AlgebraicGeometry.GenusOne (gradingK)
open Stacks.GradedSections (sectionRing)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory Stacks.SheafInternalHom.sheafifyMonoidal
  Stacks.SheafInternalHom.braidedCategory Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
  FanoThreefolds.recognitionDivisorInvertible
namespace FanoThreefolds.PanelE.API20261207

def K3SectionsStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A cls = n • B} 1 →
    ∃ t : A.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let i := D.subschemeι
      let q := i ≫ s
      let L := (Scheme.Modules.pullback i).obj A
      IsIntegral D.subscheme ∧ Smooth q ∧
      ∃ dimS : topologicalKrullDim D.subscheme = 2,
        Nonempty (Scheme.Hom.relativeDifferentialForms q 2 ≅
          SheafOfModules.unit D.subscheme.ringCatSheaf) ∧
        Subsingleton (cohomologyOverField k q (SheafOfModules.unit D.subscheme.ringCatSheaf) 1) ∧
        Scheme.Modules.IsAmple D.subscheme L ∧
        selfIntersectionNumber k q (𝟙 D.subscheme) 2 dimS.le L =
          selfIntersectionNumber k s (𝟙 X) 3 dim.le A ∧
        Function.Surjective (pullbackGlobalSections i A)

def ExpandedK3Sections : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A cls = n • B} 1 →
    ∃ t : A.sections, t.eval (op ⊤) ≠ 0 ∧
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let i := D.subschemeι
      let q := i ≫ s
      let L := (Scheme.Modules.pullback i).obj A
      IsIntegral D.subscheme ∧ Smooth q ∧
      ∃ dimS : topologicalKrullDim D.subscheme = 2,
        Nonempty (Scheme.Hom.relativeDifferentialForms q 2 ≅
          SheafOfModules.unit D.subscheme.ringCatSheaf) ∧
        Subsingleton (cohomologyOverField k q (SheafOfModules.unit D.subscheme.ringCatSheaf) 1) ∧
        Scheme.Modules.IsAmple D.subscheme L ∧
        selfIntersectionNumber k q (𝟙 D.subscheme) 2 dimS.le L =
          selfIntersectionNumber k s (𝟙 X) 3 dim.le A ∧
        Function.Surjective (pullbackGlobalSections i A)

example : K3SectionsStatement.{u} = ExpandedK3Sections.{u} := rfl
end FanoThreefolds.PanelE.API20261207
