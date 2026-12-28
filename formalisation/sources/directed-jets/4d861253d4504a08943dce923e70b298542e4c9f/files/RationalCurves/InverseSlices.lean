import RationalCurves.SectionAvoidance
import RationalCurves.IntegralSectionGrowth
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_TensorPowIsos

/-! Keep the twist by T fixed while successively imposing H. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} (H F : X.Modules)

abbrev fall (m : ℕ) := Scheme.Modules.tensor F (tensorPow (dual H) m)

def fall_zero : fall H F 0 ≅ F := tensorUnitIso F

def fall_succ (m : ℕ) : fall H F (m+1) ≅ Scheme.Modules.tensor (fall H F m) (dual H) :=
  (tensorAssocIso _ _ _).symm

def final_fall (n : ℕ) (A : X.Modules) (e : Scheme.Modules.tensor F (dual H) ≅ A) :
    fall H (tensorPow F n) (n+1) ≅ difference A H n :=
  fall_succ _ _ n ≪≫ commute _ _ ≪≫ tensorCongrRightIso _
    ((tensorPowTensorIso F (dual H) n).symm ≪≫ tensorPowMapIso e n)

variable (K : Type u) [Field K] [Infinite K]
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
  (hp : IsProjectiveOver K X) [H.IsLineBundle] (hf : Free H)

include hp hf in
theorem fall_le [F.IsCoherent] (m : ℕ) : count K (fall H F m) ≤ count K F := by
  induction m with
  | zero => exact (count_iso K (fall_zero H F)).le
  | succ m ih =>
    have := coherent_twist (tensorPow (dual H) m) F
    rw [count_iso K (fall_succ H F m)]
    exact (count_inverse K _ H hp hf).trans ih

end
end RationalCurves.Positivity
