import Negativity.DegreeSemanticEffectiveCurveDegree
import Negativity.DegreeQCartierNormalized

/-! Effective Q-Cartier divisors have nonnegative associated degree on
every proper integral curve whose generic image avoids the divisor.
One honest positive Cartier multiple suffices on a normal ambient scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem effective_nsmul_qWeilDivisor
    {Y : Scheme.{u}} (D : QWeilDivisor Y)
    (hD : Effective D) (n : ℕ) : Effective (n • D) := by
  intro y
  change 0 ≤ n • ((D : AlgebraicCycle Y ℚ) y)
  exact nsmul_nonneg (hD y) n

theorem qCartierAssociatedNormalizedDegree_nonneg_of_effective_genericAvoid
    {k : Type u} [Field k]
    {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] (D : QWeilDivisor Y) (hD : IsQCartier D)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (heff : Effective D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (havoid : P.GenericImageAvoidsSupport i) :
    0 ≤ qCartierAssociatedNormalizedDegree D hD i sC hC := by
  rw [qCartierAssociatedNormalizedDegree_eq_presentation
    D hD i sC hC n hn P hnormalY]
  have hdegree := P.associatedNormalizedDegree_nonneg_of_effective_genericAvoid
    hnormalY (effective_nsmul_qWeilDivisor D heff n)
    i sC hC havoid
  exact div_nonneg hdegree (by positivity)

end Negativity
