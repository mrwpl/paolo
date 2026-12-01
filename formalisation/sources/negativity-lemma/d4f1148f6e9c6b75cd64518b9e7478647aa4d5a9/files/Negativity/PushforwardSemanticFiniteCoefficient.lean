import Negativity.PushforwardSemanticFiniteIso
import Negativity.PushforwardSemanticLocalOrdinary

/-! Finite birational maps to normal targets preserve ordinary Weil
coefficients on affine neighborhoods. This removes the residue-degree weight
from the cycle pushforward without an abstract pushforward axiom. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finite_birational_pushforward_apply_on_affine
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) (hf : IsBirationalMorphism f) [IsFinite f]
    (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V]
    (D : QWeilDivisor Y) (y : Y) (hy : f.base y ∈ V) :
    (pushforwardCycle f D) (f.base y) = (D : AlgebraicCycle Y ℚ) y := by
  letI : IsIso (f ∣_ V) :=
    finite_birational_normal_isIso_on_affine hnormal f hf V hV
  exact pushforwardCycle_apply_on_isomorphism_neighborhood f V D y hy

end Negativity
