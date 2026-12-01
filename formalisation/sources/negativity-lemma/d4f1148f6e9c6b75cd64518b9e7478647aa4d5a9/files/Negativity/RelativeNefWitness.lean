import Negativity.RelativeNefProvisional

/-! A nonvacuity and all-presentation characterization of the provisional
relative-nef predicate on a normal ambient variety. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- On a normal ambient variety, the provisional nef predicate means that
the signed normalized degree is nonnegative for *every* honest positive
Cartier presentation on *every* contracted proper integral curve. -/
theorem isNefOverProvisional_iff_all_presentations
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (D : QWeilDivisor Y)
    (hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) :
    IsNefOverProvisional f D ↔
      IsQCartier D ∧
        ∀ C : ContractedCurve f, ∀ n : ℕ, 0 < n →
          ∀ P : CartierPresentation (n • D),
            0 ≤ @CartierPresentation.associatedNormalizedDegree
              (X.residueField C.x) inferInstance Y C.C inferInstance
              inferInstance C.integral (n • D) P C.i C.sC C.proper
              C.dimension_one / (n : ℚ) := by
  constructor
  · rintro ⟨hD, hnef⟩
    refine ⟨hD, ?_⟩
    intro C n hn P
    have hspec := @qCartierAssociatedNormalizedDegree_eq_presentation
      (X.residueField C.x) inferInstance Y C.C inferInstance
      inferInstance C.integral D hD C.i C.sC C.proper
      C.dimension_one n hn P hnormalY
    rw [← hspec]
    exact hnef C
  · rintro ⟨hD, hall⟩
    refine ⟨hD, ?_⟩
    intro C
    let n := Classical.choose hD
    let hn := (Classical.choose_spec hD).1
    let P : CartierPresentation (n • D) :=
      Classical.choice (Classical.choose_spec hD).2
    have hspec := @qCartierAssociatedNormalizedDegree_eq_presentation
      (X.residueField C.x) inferInstance Y C.C inferInstance
      inferInstance C.integral D hD C.i C.sC C.proper
      C.dimension_one n hn P hnormalY
    rw [hspec]
    exact hall C n hn P

end Negativity
