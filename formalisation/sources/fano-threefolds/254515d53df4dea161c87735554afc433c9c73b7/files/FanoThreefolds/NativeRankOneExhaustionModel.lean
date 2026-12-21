import FanoThreefolds.PanelGRankOneTarget
import FanoThreefolds.PanelBClassificationProposal
import FanoThreefolds.NativeIndexOneRecognitionModel

open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelF.RankOneExhaustion

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The degree is the cube of the line used in the presentation. -/
def IndexTwoModels (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] : Prop :=
  let d := selfIntersectionNumber k s (𝟙 X) 3 dim.le H
  (d = 1 ∧ PanelB.DegreeOne.HasPolarizedWeightedSextic s H) ∨
  (d = 2 ∧ PanelB.DegreeBound.HasPolarizedDoubleSolid s H) ∨
  (d = 3 ∧ HasPolarizedCubicPresentation s H) ∨
  (d = 4 ∧ HasPolarizedTwoQuadrics s H) ∨
  (d = 5 ∧ PanelB.HasDegreeFivePresentation s H)

/-- At index one the complete anticanonical system gives the genus and
the presentation. Its two alternatives in each of genera three and six
and the varying net in genus twelve are part of the conclusion. -/
def IndexOneModels (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) : Prop :=
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
  let g := PanelE.GenusBound.anticanonicalGenus s
  Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a)) ∧
  FiniteDimensional k (globalSectionsOverField k s A) ∧
  selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 * g - 2 ∧
  (Module.finrank k (globalSectionsOverField k s A) : ℤ) = g + 2 ∧
  2 ≤ g ∧ g ≤ 12 ∧ g ≠ 11 ∧ PanelE.GenusBound.allowed g ∧
  PanelE.IndexOneRecognition.Presentation s g

/-- A model of this very structure map, with the same ample generator
as in the anticanonical tensor-power formula. -/
def PolarizedModel (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (r : ℤ)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] : Prop :=
  (r = 4 ∧ PanelG.HasPolarizedProjectiveThreeSpace s H) ∨
  (r = 3 ∧ PanelG.HasPolarizedSmoothQuadricModel s H) ∨
  (r = 2 ∧ Nonempty (sheafDual (canonicalBundle s) ≅ Stacks.SheafOfModules.schemeTensor X H H) ∧
    IndexTwoModels s dim H) ∨
  (r = 1 ∧ H = sheafDual (canonicalBundle s) ∧ IndexOneModels s dim)

end FanoThreefolds.PanelF.RankOneExhaustion
