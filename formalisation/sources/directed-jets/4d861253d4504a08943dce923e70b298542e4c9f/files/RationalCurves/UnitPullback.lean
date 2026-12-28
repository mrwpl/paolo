import RationalCurves.PulledPairing
import MiyaokaMori.AlgebraicGeometry.Modules.TotalSpace.TotalSpaceSectionConstructions

/-! Pulling back the unit section through the canonical unit isomorphism.
The adjunction identity uses the formula for the unit of the monoidal
structure in the underlying module library. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {W : X.Opens} {A : Y.Opens}

theorem pull_one_top (W : X.Opens) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (along f (SheafOfModules.unit X.ringCatSheaf) W (1 : Γ(X,W))) =
        (1 : Γ(Y,f ⁻¹ᵁ W)) := by
  have e := homEquiv_pullbackUnitIso_hom_app_one f W
  rw [Adjunction.homEquiv_unit] at e
  exact e

theorem pull_one (h : A ≤ f ⁻¹ᵁ W) :
    (pullbackUnitIso f).inv.app A (1 : Γ(Y,A)) =
      pullbackSectionsOn f (SheafOfModules.unit X.ringCatSheaf) W A h (1 : Γ(X,W)) := by
  let U := SheafOfModules.unit X.ringCatSheaf
  have h₀ : (pullbackUnitIso f).inv.app (f ⁻¹ᵁ W) (1 : Γ(Y,f ⁻¹ᵁ W)) =
      along f U W (1 : Γ(X,W)) := by
    rw [← pull_one_top f W,← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id]
    rfl
  have hh := Pfaffian.res_apply (pullbackUnitIso f).inv h (1 : Γ(Y,f ⁻¹ᵁ W))
  change (pullbackUnitIso f).inv.app A (restriction h 1) = _ at hh
  rw [map_one,h₀] at hh
  exact hh

end
end RationalCurves.Tangent
