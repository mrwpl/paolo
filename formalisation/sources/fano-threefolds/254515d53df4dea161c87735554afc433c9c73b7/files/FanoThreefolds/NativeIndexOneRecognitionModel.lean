import FanoThreefolds.PanelEGenusTwoSexticTarget
import FanoThreefolds.LowGenusTargets
import FanoThreefolds.NativeGenusBoundModel
import FanoThreefolds.NativeGenusSixRecognitionModel
import FanoThreefolds.NativeGenusSevenRecognitionModel
import FanoThreefolds.NativeGenusEightRecognitionModel
import FanoThreefolds.NativeGenusNineRecognitionModel
import FanoThreefolds.NativeGenusTenRecognitionModel
import FanoThreefolds.NativeGenusTwelveRecognitionModel

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.IndexOneRecognition

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The complete degree-two morphism and the actual sextic cover over its base.
The same sextic determines the branch ideal, the odd product and the projection. -/
def SexticPresentation (s : X ⟶ Spec (.of k)) : Prop :=
  let A := sheafDual (canonicalBundle s)
  Module.finrank k (globalSectionsOverField k s A) = 4 ∧
  Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) ∧
  ∃ π : X ⟶ DoubleSolidBase k, HasCompleteDoubleSolidMap s A π ∧
    ∃ F : polyGrading k 3 6, F.val ≠ 0 ∧ IsSmoothSexticBranch F ∧
      SexticBranchIdealAgreement F ∧ HasSexticPushforwardAlgebra π F ∧
      ∃ e : X ≅ SexticDoubleCover F, e.hom ≫ sexticDoubleProjection F = π

/-- Each genus equality is paired with the full presentation of this very
structure map. The two forms in genus three and the two vertex positions in
genus six belong to their respective geometric alternatives. -/
def Presentation (s : X ⟶ Spec (.of k)) (g : ℤ) : Prop :=
  (g = 2 ∧ SexticPresentation s) ∨
  (g = 3 ∧ LowGenus.GenusThreePresentation s) ∨
  (g = 4 ∧ LowGenus.GenusFourPresentation s) ∨
  (g = 5 ∧ LowGenus.GenusFivePresentation s) ∨
  (g = 6 ∧ GenusSixRecognition.Presentation s) ∨
  (g = 7 ∧ GenusSevenRecognition.Presentation s) ∨
  (g = 8 ∧ GenusEightRecognition.Presentation s) ∨
  (g = 9 ∧ GenusNineRecognition.Presentation s) ∨
  (g = 10 ∧ GenusTenRecognition.Presentation s) ∨
  (g = 12 ∧ GenusTwelveRecognition.Presentation s)

end FanoThreefolds.PanelE.IndexOneRecognition
