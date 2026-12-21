import FanoThreefolds.NativeGenusSixRecognitionModel

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

/-- Intrinsic recognition of every smooth projective integral Fano threefold
of numerical Picard number one, exact integral index one and genus six. -/
def GenusSixRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    GenusBound.anticanonicalGenus s = 6 → Presentation s

end FanoThreefolds.PanelE.GenusSixRecognition
