import FanoThreefolds.APIFanoVanishingTarget
import FanoThreefolds.PanelEGenus

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelG.API20261207

theorem fanoStructureSheafVanishingStatement_proved : FanoStructureSheafVanishingStatement.{u} := by
  refine fun k _ _ _ X s _ _ dim ample q hq => ?_
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := threefoldAnticanonicalInvertible s dim
  have van := PanelE.anticanonicalPowerHigherVanishing s dim A (Iso.refl A) ample 0 q hq
  let e := cohomologyOverFieldIso k s (Stacks.Ample.tensorPowModuleZeroIso X A) q
  exact e.toLinearEquiv.toEquiv.subsingleton_congr.mp van

end FanoThreefolds.PanelG.API20261207
