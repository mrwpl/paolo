import Negativity.TargetInterface

/-! The target's normal-variety structure supplies the Noetherian target
premise in Stacks 33.17.3. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem normalVariety_isNoetherian
    {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsNormalVariety sX] :
    IsNoetherian X := by
  exact { toIsLocallyNoetherian := inferInstance
          toCompactSpace := QuasiCompact.compactSpace_of_compactSpace sX }

end Negativity
