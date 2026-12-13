import FanoThreefolds.NativeGenusSevenExistenceModel
import FanoThreefolds.NativeGenusSevenConstructionTarget

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- A smooth open of ordered hyperplanes in the literal half-spin model. It has
a point over the original field and the displayed conclusion on its geometric fibres. -/
def GenusSevenExistenceStatement : Prop :=
  Fintype.card Index = 112 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Space k).Opens,
      (∃ L : Fin 7 → Form k, coefficientPoint k L (IsLocalRing.closedPoint k) ∈ U) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K] (L : Fin 7 → Form K),
        coefficientPoint k L (IsLocalRing.closedPoint K) ∈ U →
        LinearIndependent K L ∧ Nonempty (sectionIdeal L).subscheme ∧
        topologicalKrullDim (sectionIdeal L).subscheme = 3 ∧
        SmoothOfRelativeDimension 3 ((sectionIdeal L).subschemeι ≫ projToSpecCoeff K 15) ∧
        ModelConclusion (sectionIdeal L).subschemeι

end FanoThreefolds.PanelE.GenusSeven.Existence
