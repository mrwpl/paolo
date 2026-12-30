import RationalCurves.TwistedSections

/-! Actual section dimensions, viewed up to agreement at every
sufficiently large twist. The cost records one inverse twist by H. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open scoped AlgebraicGeometry
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

open Filter
variable (T H : X.Modules) (F : X.Modules)

def sizes : Tail :=
  tailOf fun n => count K (Scheme.Modules.tensor F (tensorPow T n))

def cost : Tail := sizes K T F - sizes K T (Scheme.Modules.tensor F (dual H))

theorem sizes_iso {F G : X.Modules} (e : F ≅ G) : sizes K T F = sizes K T G := by
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => count_iso K (tensorCongrLeftIso e _)

theorem cost_iso {F G : X.Modules} (e : F ≅ G) : cost K T H F = cost K T H G := by
  rw [cost,cost,sizes_iso K T e,sizes_iso K T (tensorCongrLeftIso e _)]

theorem sizes_zero [IsNoetherian X] [T.IsLineBundle] (h : IsZero F) : sizes K T F = 0 := by
  change sizes K T F = tailOf (fun _ => 0)
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => count_tensor_zero K (tensorPow T n) h

theorem cost_zero [IsNoetherian X] [T.IsLineBundle] [H.IsLineBundle] (h : IsZero F) : cost K T H F = 0 := by
  unfold cost
  have : (MonoidalCategory.tensorRight (dual H)).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle (dual H)
  rw [sizes_zero K T F h,sizes_iso K T (tensorIsoTensorObj F (dual H))]
  exact sub_eq_zero.mpr (sizes_zero K T _ ((MonoidalCategory.tensorRight (dual H)).map_isZero h)).symm

theorem sizes_shift : sizes K T (Scheme.Modules.tensor F T) = shift (sizes K T F) := by
  change sizes K T (Scheme.Modules.tensor F T) =
    tailOf fun n => count K (Scheme.Modules.tensor F (tensorPow T (n+1)))
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun n => count_iso K (tensorAssocIso _ _ _ ≪≫ tensorCongrRightIso F ?_)
  exact commute T (tensorPow T n)

def swap (B L : X.Modules) :
    Scheme.Modules.tensor (Scheme.Modules.tensor F B) L ≅
      Scheme.Modules.tensor (Scheme.Modules.tensor F L) B :=
  tensorAssocIso _ _ _ ≪≫ tensorCongrRightIso _ (commute B L) ≪≫ (tensorAssocIso _ _ _).symm

theorem cost_shift : cost K T H (Scheme.Modules.tensor F T) = shift (cost K T H F) := by
  rw [cost,cost,map_sub,sizes_shift,sizes_iso K T (swap F T (dual H)),sizes_shift]

end
end RationalCurves.Positivity
