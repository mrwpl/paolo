import RationalCurves.FibreValuePullback
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackUnitOpenImmersion

/-! Vanishing in a restricted sheaf uses the same point and the
same section through the open immersion. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory TensorProduct
universe u
namespace RationalCurves.Value
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3800

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)
    (W : X.Opens) (s : Γ(M,j ''ᵁ W)) (x : X) (hx : x ∈ W)

theorem zeroAt_open :
    zeroAt (M := M.restrict j) (U := W) s x hx ↔
      zeroAt s (j x) ((le_of_eq (j.preimage_image_eq W).symm) hx) := by
  have e := zeroAt_iso ((restrictFunctorIsoPullback j).app M) (U := W) s x hx
  rw [restrictFunctorIsoPullback_hom_app_apply] at e
  exact e.symm.trans (zeroAt_pull j s x (le_of_eq (j.preimage_image_eq W).symm) hx)

end
end RationalCurves.Value
