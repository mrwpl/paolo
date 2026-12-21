import FanoThreefolds.NativeRankOneExhaustionModel

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (schemeTensorPower)

universe u
namespace FanoThreefolds.PanelF.RankOneExhaustion

/-- The exact integral index, primitive ample polarization and corresponding
model of every smooth rank-one Fano threefold over its original field. -/
def RankOneExhaustionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    ∃ r : ℤ, 1 ≤ r ∧ r ≤ 4 ∧
      IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} r ∧
      ∃ (H : X.Modules) (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
        letI := h.toAlgebraicGeometry
        Scheme.Modules.IsAmple X H ∧
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        Nonempty (A ≅ schemeTensorPower X H h r) ∧ PolarizedModel s dim r H

end FanoThreefolds.PanelF.RankOneExhaustion
