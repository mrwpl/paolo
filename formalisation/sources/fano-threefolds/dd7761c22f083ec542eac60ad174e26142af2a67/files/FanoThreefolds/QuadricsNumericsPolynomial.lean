module
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch
import all StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules.Invertible (tensorPower)
universe u

namespace FanoThreefolds

/-- The Euler polynomial evaluated at every integral tensor power, together with its
leading coefficient in the actual numerical intersection pairing. -/
public theorem tensorEulerPolynomialWithDegree {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (d : ℕ) (hd : topologicalKrullDim X = (d : WithBot ℕ∞))
    (H : X.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H] :
    ∃ p : Polynomial ℚ, p.degree ≤ (d : WithBot ℕ) ∧
      (∀ n : ℤ, p.eval (n : ℚ) =
        ((@eulerCharacteristic k _ X s _ (tensorPower X.presheaf X.ringCatSheaf.2 H n)
          (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _) : ℤ) : ℚ)) ∧
      (selfIntersectionNumber k s (𝟙 X) d hd.le H : ℚ) = (d.factorial : ℚ) * p.coeff d := by
  obtain ⟨p,deg,values⟩ := AlgebraicGeometry.exists_eulerPolynomial_tensorPower k s d hd H
  exact ⟨p, deg, values, AlgebraicGeometry.selfIntersectionNumber_eq_factorial_mul_coeff
    k s d hd H p deg values⟩

end FanoThreefolds
