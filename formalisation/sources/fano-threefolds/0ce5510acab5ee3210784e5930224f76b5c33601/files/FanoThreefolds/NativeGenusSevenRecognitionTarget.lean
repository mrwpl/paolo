import FanoThreefolds.NativeGenusSevenRecognitionModel

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

/-- Intrinsic recognition of a genus-seven Fano threefold over its original field. -/
def GenusSevenRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    GenusBound.anticanonicalGenus s = 7 → Presentation s

end FanoThreefolds.PanelE.GenusSevenRecognition
