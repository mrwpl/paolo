import RationalCurves.DeterminantOnRegular
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualPullbackCommute
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModulesTensorPowCanonicalIso

/-! Transport a negative power across pullback of a line and a given
identification of its pullback. Use the left tensor convention of the
monomial determinant. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {L : X.Modules} {D : Y.Modules}

def powers (e : (Scheme.Modules.pullback f).obj L ≅ D) :
    (m : ℕ) → (Scheme.Modules.pullback f).obj (moduleTensorPower L m) ≅ moduleTensorPower D m
  | 0 => pullbackUnitIso f
  | m+1 =>
    pullbackTensorIso f L (moduleTensorPower L m) ≪≫ tensorIsoTensorObj _ _ ≪≫
      (e ⊗ᵢ powers e m) ≪≫ (tensorIsoTensorObj _ _).symm

def negative [L.IsLineBundle] (e : (Scheme.Modules.pullback f).obj L ≅ D) (m : ℕ) :
    (Scheme.Modules.pullback f).obj (moduleNegativePower L m) ≅ moduleNegativePower D m :=
  powers f ((Classical.choice (dual_pullback f L)).symm ≪≫ moduleSheafDualIso e.symm) m

end
end RationalCurves.Wedge
