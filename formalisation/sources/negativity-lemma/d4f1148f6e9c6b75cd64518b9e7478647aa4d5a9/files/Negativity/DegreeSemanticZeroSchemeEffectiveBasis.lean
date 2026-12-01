import Negativity.DegreeSemanticZeroSchemeEffectiveLocal
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk

/-! A rank-one dual basis gives an actual basis at every stalk of its open. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

theorem effectiveCartier_dualBasis_stalkBasis
    {C : Scheme.{u}} (L : C.Modules) {U : C.Opens}
    (b : Stacks.SheafOfModules.DualBasisOne C.sheaf.obj
      (structureSheafRing C.toRingedSpace).property L U)
    (x : C) (hx : x ∈ U) :
    Stacks.Divisors.IsStalkBasis L x
      (L.presheaf.germ U x hx (dualBasisSection L b)) := by
  apply Stacks.Divisors.isStalkBasis_germ_of_bijective_smul
    (L := L) (dualBasisSection L b) ?_ x hx
  intro V hV
  let bV := b.restrict (homOfLE hV)
  have hframe : L.presheaf.map (homOfLE hV).op (dualBasisSection L b) =
      dualBasisSection L bV := (dualBasisSection_restrict b hV).symm
  rw [hframe]
  constructor
  · intro r s hrs
    have h := congrArg (fun t : Γ(L, V) =>
      evalAt L (dualBasisCoord L bV) t) hrs
    simpa only [evalAt_smul_right, evalAt_dualBasisSection, smul_eq_mul, mul_one]
      using h
  · intro t
    exact ⟨evalAt L (dualBasisCoord L bV) t,
      smul_dualBasisSection bV t⟩

end Negativity
