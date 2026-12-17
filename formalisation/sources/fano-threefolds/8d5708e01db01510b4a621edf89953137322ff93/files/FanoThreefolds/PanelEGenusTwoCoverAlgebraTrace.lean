import FanoThreefolds.PanelEGenusTwoCoverAlgebraOddLine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE

theorem genusTwoCoverAlgebraForMap : GenusTwoCoverAlgebraForMapStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample volume π _ _ tri ⟨pol⟩ rank => ?_
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let P := DoubleSolidBase k
  let p := projToSpecCoeff k 3
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 3
  letI : IsNormal P := isNormal_of_isRegular P (isRegular_of_smooth_over_field p)
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := rank
  let τ := doubleCoverTrace p π
  have ht := doubleCoverTrace_retracts p π
  obtain ⟨b⟩ := genusTwoKernelIsoNegThree s dim A (Iso.refl A) ample volume π tri pol rank τ ht
  let e : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅
      doubleCoverStructure P ⊞ doubleSolidTwist k (-3) :=
    doubleCoverKernelSplitting π τ ht ≪≫ biprod.mapIso (C := P.Modules)
    (Iso.refl (doubleCoverStructure P)) b
  refine ⟨b, e, ht, ?_, ?_, doubleCoverTrace_kernel_product p π⟩
  · simp [e] <;> exact doubleCoverKernelSplitting_even π τ ht
  · simp [e, Category.assoc] <;> exact doubleCoverKernelSplitting_odd π τ ht

end FanoThreefolds.PanelE
