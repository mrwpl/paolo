import RationalCurves.PositiveAmplePowers

/-! Uniform curve tests are invariant under the simultaneous rescaling
needed to have a free pair. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open CurveDegree
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {T H : X.Modules} [T.IsLineBundle] [H.IsLineBundle] {b : ℤ}

theorem Tests.power (w : Tests K T H b) (m : ℕ) :
    Tests K (tensorPow T m) (tensorPow H m) b := by
  intro Y _ _ _ _ i _ _ h
  rw [along_pow,along_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (w Y i h) (Int.natCast_nonneg m)

theorem Tests.restrict {A : X.Modules} [A.IsLineBundle]
    (e : Scheme.Modules.tensor A H ≅ T)
    {Y : Scheme.{u}} (i : Y ⟶ X) :
    Nonempty (Scheme.Modules.tensor ((Scheme.Modules.pullback i).obj A)
      ((Scheme.Modules.pullback i).obj H) ≅ ((Scheme.Modules.pullback i).obj T)) :=
  ⟨(pullbackTensorIso i A H).symm ≪≫ (Scheme.Modules.pullback i).mapIso e⟩

def drop_iso (A : X.Modules) (e : Scheme.Modules.tensor A H ≅ T) :
    Scheme.Modules.tensor T (dual H) ≅ A :=
  tensorCongrLeftIso e.symm _ ≪≫ tensorAssocIso _ _ _ ≪≫
    tensorCongrRightIso A (Classical.choice (SheafOfModules.IsLineBundle.tensor_dual_iso H)) ≪≫
    tensorUnitIso A

def multiple_drop (A : X.Modules) (e : Scheme.Modules.tensor A H ≅ T) (m : ℕ) :
    Scheme.Modules.tensor (tensorPow T m) (dual (tensorPow H m)) ≅ tensorPow A m :=
  drop_iso _ ((tensorPowTensorIso A H m).symm ≪≫ tensorPowMapIso e m)

end
end RationalCurves.Positivity
