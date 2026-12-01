import Negativity.RelativeNefWitness
import Negativity.RelativeNefNegation
import Negativity.DegreeNormalizedSheafCharacterization

/-! Relative nefness via the signed degree of the actual pulled Cartier
sheaf transition cocycle on the intrinsic finite normalization of every
proper integral contracted curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- A Q-Cartier divisor is relatively nef when every genuine positive
Cartier presentation has nonnegative signed normalized degree on every
proper integral curve contracted by `f`. The degree is computed from the
actual pullback of generator-change units of the associated module sheaf;
it is defined even when a curve lies in the divisor support. The universal
presentation quantifier makes this definition independent of any chosen
Cartier index or presentation. -/
def IsNefOver
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (D : QWeilDivisor Y) : Prop :=
  IsQCartier D ∧
    ∀ C : ContractedCurve f, ∀ n : ℕ, 0 < n →
      ∀ P : CartierPresentation (n • D),
        0 ≤ @CartierPresentation.associatedNormalizedDegree
          (X.residueField C.x) inferInstance Y C.C inferInstance
          inferInstance C.integral (n • D) P C.i C.sC C.proper
          C.dimension_one / (n : ℚ)

/-- On the normal ambient variety of the target theorem, the universal
definition agrees with the earlier intrinsic choice-independent
Q-Cartier degree predicate. -/
theorem isNefOver_iff_provisional
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (D : QWeilDivisor Y)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    IsNefOver f D ↔ IsNefOverProvisional f D := by
  exact (isNefOverProvisional_iff_all_presentations f D hnormalY).symm

/-- The sign form used by the Negativity Lemma: relative nefness of `-D`
means nonpositive degree of `D` on every contracted proper integral curve. -/
theorem isNefOver_neg_iff
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (f : Y ⟶ X) {D : QWeilDivisor Y} (hD : IsQCartier D) :
    IsNefOver f (-D) ↔
      ∀ C : ContractedCurve f,
        @qCartierAssociatedNormalizedDegree
          (X.residueField C.x) inferInstance Y C.C inferInstance
          inferInstance C.integral D hD C.i C.sC C.proper C.dimension_one ≤ 0 := by
  exact (isNefOver_iff_provisional f (-D) hnormalY).trans
    (isNefOverProvisional_neg_iff hnormalY f hD)

end Negativity
