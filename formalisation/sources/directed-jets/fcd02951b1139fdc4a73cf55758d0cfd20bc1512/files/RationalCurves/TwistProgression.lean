import RationalCurves.AmpleDirectImages
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_TensorPowIsos

/-! Clearing denominators for the proposed ample rational line. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}} (p : Y ⟶ C) (A : Y.Modules) (B : C.Modules) (q z : ℕ)

def powerRight (B : C.Modules) : (n : ℕ) → moduleTensorPower B n ≅ tensorPow B n
  | 0 => Iso.refl _
  | n+1 => tensorIsoTensorObj _ _ ≪≫ β_ B _ ≪≫ (tensorIsoTensorObj _ _).symm ≪≫
      tensorCongrLeftIso (powerRight B n) B

abbrev rationalLine :=
  Scheme.Modules.tensor (tensorPow A q)
    (tensorPow ((Scheme.Modules.pullback p).obj B) z)

def power_comp (w : ℕ) :
    tensorPow (tensorPow A q) w ≅ tensorPow A (w*q) :=
  tensorPowMulIso A q w ≪≫ eqToIso (congrArg (tensorPow A) (Nat.mul_comm q w))

def powers (w : ℕ) :
    tensorPow (rationalLine p A B q z) w ≅
      adjusted p (tensorPow A (w*q)) (moduleTensorPower B (w*z)) :=
  tensorPowTensorIso _ _ w ≪≫
    tensorCongrLeftIso (power_comp A q w) _ ≪≫
    tensorCongrRightIso _ (power_comp _ z w ≪≫
      (pullbackTensorPowIso p B _).symm ≪≫
      (Scheme.Modules.pullback p).mapIso (powerRight B _).symm)

end
end RationalCurves.Fibre
