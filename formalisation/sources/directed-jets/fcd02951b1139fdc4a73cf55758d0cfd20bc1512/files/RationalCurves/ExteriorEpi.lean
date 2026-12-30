import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorTensorStalk
import MiyaokaMori.AlgebraicGeometry.Modules.Stalk.ModulesStalkCriteria

/-! Surjectivity on stalks passes to exterior powers. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.ExteriorTensorStalk
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Scheme.{u}} {M N : X.Modules}

theorem epi (n : ℕ) (p : M ⟶ N) [Epi p] : Epi (moduleExteriorMap X n p) := by
  apply MiyaokaMori.ModulesStalkCriteria.epi_of_stalkMap_surjective
  intro x y
  let a := moduleExteriorPowerStalkEquiv X M x n
  let b := moduleExteriorPowerStalkEquiv X N x n
  have hp : Function.Surjective (moduleStalkMap X x p) :=
    MiyaokaMori.FreeStalk.stalkMap_surjective_of_epi p x
  have h : Function.Surjective (_root_.exteriorPower.map n (moduleStalkMap X x p)) :=
    _root_.exteriorPower.map_surjective hp
  obtain ⟨v,hv⟩ := h (b y)
  refine ⟨a.symm v, b.injective ?_⟩
  change moduleExteriorPowerStalkEquiv X N x n
    (moduleStalkMap X x (exteriorMap p n) (a.symm v)) = b y
  rw [stalkMap_exteriorMap, a.apply_symm_apply, hv]

end
end RationalCurves.Wedge
