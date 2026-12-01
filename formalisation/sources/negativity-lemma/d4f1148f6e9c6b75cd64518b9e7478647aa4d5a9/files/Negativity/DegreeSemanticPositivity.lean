import Negativity.DegreeSemanticNormalCurve

/-! Positivity of the genuine residue-degree-weighted cycle degree, and
its associated-sheaf consequence on a normal proper curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- An effective rational Weil divisor on a proper curve has
nonnegative weighted degree. This is the canonical-section case of the
standard positivity principle for line-bundle degree. -/
theorem curveWeilDegree_nonneg_of_effective
    {k : Type u} [Field k]
    {C : Scheme.{u}} (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (D : QWeilDivisor C) (hD : Effective D) :
    0 ≤ curveWeilDegree sC D := by
  unfold curveWeilDegree
  apply finsum_nonneg
  intro x
  exact nsmul_nonneg (hD x) (sC.residueDegree x)

/-- For a normal proper curve, the degree of the actual associated
Cartier-sheaf cocycle is nonnegative when its represented Weil divisor is
effective. -/
theorem CartierPresentation.associatedDegree_id_nonneg_of_effective
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsNoetherian C]
    {D : QWeilDivisor C} (P : CartierPresentation D)
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hD : Effective D)
    (y₀ : C) (h₀ : genericPoint C ∈ P.chart y₀) :
    0 ≤ P.associatedRationalSectionDegreeFrom (𝟙 C) sC y₀ h₀ := by
  rw [P.associatedDegree_id_eq_weilDegree hC hnormal sC y₀ h₀]
  exact curveWeilDegree_nonneg_of_effective sC D hD

end Negativity
