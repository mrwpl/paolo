import Negativity.TargetInterface
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! A normal variety in the locked Negativity Lemma interface satisfies the
Stacks scheme normality class, whose two stalk conditions are already present. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

theorem normalVariety_isNormal_stacks
    {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsNormalVariety sY] :
    AlgebraicGeometry.IsNormal Y where
  stalk_isDomain _ := inferInstance
  stalk_normal x := IsNormalVariety.integrallyClosed_stalk sY x

end Negativity
