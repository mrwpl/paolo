import FanoThreefolds.RecognitionGeometry
import FanoThreefolds.RecognitionEmbedding

open AlgebraicGeometry CategoryTheory MonoidalCategory
universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionReductionMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The remaining geometric condition, formulated on actual closed subschemes of degree two. -/
def IntrinsicCubicSeparationStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3 → SurjectsOnDegreeTwo s H

/-- Once separation on degree-two subschemes is supplied, the rest of intrinsic
cubic recognition follows on the original polarized threefold. -/
theorem intrinsicCubicRecognition_of_degreeTwoSeparation
    (separates : IntrinsicCubicSeparationStatement.{u}) : IntrinsicCubicRecognitionStatement.{u} := by
  intro k _ _ _ X s hX _ hd H _ ample square cube
  have count := recognitionSectionCount s hd H ample square cube
  obtain ⟨j, hj, triangle, ⟨iso⟩⟩ := recognitionEmbedding_of_degreeTwo s H count
    (separates k X s hd H ample square cube)
  letI := hj
  exact ⟨count, ⟨4, j, hj, triangle, ⟨iso⟩⟩,
    cubicPresentation_of_polarized_fourSpace_embedding s hd H ample square j triangle iso⟩

end FanoThreefolds
