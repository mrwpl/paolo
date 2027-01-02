import RationalCurves.AmpleDescent

/-! Numerical consequence in the form used on the directed closure.
The violating curve is integral, closed and defined over K. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open CurveDegree
variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
  (hp : IsProjectiveOver K X) (L H : X.Modules) [L.IsLineBundle] [H.IsLineBundle] (hH : IsAmple H)

include hp hH in
theorem adverse_curve (m : ℕ) (hm : 0 < m) (hn : ¬ IsAmple L) :
    ∃ R : AlgebraicGeometry.Proj.SchemeOver K, ∃ _h₁ : IsIntegral R.scheme,
    ∃ _h₂ : IsNoetherian R.scheme, ∃ _h₃ : IsProper R.toBase,
    ∃ hd : topologicalKrullDim R.scheme = 1,
    ∃ j : R.scheme ⟶ X, ∃ _ : IsClosedImmersion j,
    j ≫ (X ↘ Spec (CommRingCat.of K)) = R.toBase ∧
    m * along R hd.le j L < along R hd.le j H := by
  by_contra hall
  apply hn
  refine ample_test K hp L H hH m hm ?_
  intro Y _ h₁ h₂ h₃ j h₄ h₅ hd
  rw [one_mul,along_pow]
  exact le_of_not_gt fun h => hall ⟨asCurve K Y,h₁,h₂,h₃,hd,j,h₄,h₅.comp_over,h⟩

end
end RationalCurves.Positivity
