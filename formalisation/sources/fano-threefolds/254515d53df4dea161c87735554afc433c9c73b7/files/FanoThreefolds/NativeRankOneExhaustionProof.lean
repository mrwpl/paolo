import FanoThreefolds.NativeRankOneExhaustionTarget
import FanoThreefolds.PanelGRankOneAssembly
import FanoThreefolds.PanelBIndexTwoModels
import FanoThreefolds.CubicIndex
import FanoThreefolds.NativeIndexOneRecognitionProof

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (schemeTensor isInvertible_schemeTensor picardClass_schemeTensor)

universe u
namespace FanoThreefolds.PanelF.RankOneExhaustion

set_option maxHeartbeats 2400000 in
/-- Intrinsic rank-one exhaustion over the original field. Each branch
returns its polarization together with its geometric presentation. -/
theorem rankOneExhaustionStatement_proved : RankOneExhaustionStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample rho => ?_
  let A := sheafDual (canonicalBundle s)
  let invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
  obtain ⟨_, _, _, _, r, lower, upper, _, index⟩ :=
    PanelG.rankOneReductionStatement_proved k X s dim ample rho
  refine ⟨r, lower, upper, index, ?_⟩
  rcases (show (r = 4 ∨ r = 3) ∨ r = 2 ∨ r = 1 by omega) with high | rfl | rfl
  · obtain ⟨H, h, ampleH, gen, power, model⟩ :=
      PanelG.rankOneHighIndexRecognitionStatement_proved k X s dim ample rho r index high
    refine ⟨H, h, ampleH, gen, power, ?_⟩
    unfold PolarizedModel
    rcases model with space | quadric
    · exact Or.inl space
    · exact Or.inr (Or.inl quadric)
  · obtain ⟨H, h, i, ampleH, gen, square, models⟩ :=
      PanelB.DegreeBound.rankOneIndexTwoModelStatement_proved k X s dim a ample rho index
    let _ : Stacks.Ample.IsInvertibleModule X H := i
    -- Convert this model's actual square comparison into the integer power formula.
    have twice : X.picardClass A a = (2 : ℤ) • X.picardClass H h := calc
      X.picardClass A a =
          X.picardClass (schemeTensor X H H) (isInvertible_schemeTensor X H H h h) :=
        (X.picardClass_eq_iff A _ a _).mpr square
      _ = X.picardClass H h + X.picardClass H h := picardClass_schemeTensor X H H h h
      _ = (2 : ℤ) • X.picardClass H h := (two_zsmul _).symm
    refine ⟨H, h, ampleH, gen, (tensorPowerIso_iff_picardClass_eq_zsmul A H a h 2).2 twice, ?_⟩
    unfold PolarizedModel
    exact Or.inr (Or.inr (Or.inl ⟨rfl, square, models⟩))
  · have models : IndexOneModels s dim :=
      PanelE.IndexOneRecognition.indexOneRecognitionStatement_proved k X s dim ample rho index
    -- Here the primitive generator is the anticanonical line itself.
    have power := (tensorPowerIso_iff_picardClass_eq_zsmul A A a a 1).2 (one_zsmul _).symm
    refine ⟨A, a, ample, models.1, power, ?_⟩
    unfold PolarizedModel
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, models⟩))

end FanoThreefolds.PanelF.RankOneExhaustion
