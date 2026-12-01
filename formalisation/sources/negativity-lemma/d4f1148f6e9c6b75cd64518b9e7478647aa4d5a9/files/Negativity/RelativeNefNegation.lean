import Negativity.RelativeNefProvisional
import Negativity.DegreeQCartierNegation

/-! A sign characterization of the provisional relative-nef predicate. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- For a normal target variety, provisional nefness of `-D` is exactly
nonpositivity of the signed normalized Q-degree of `D` on every proper
integral curve contracted by the morphism. -/
theorem isNefOverProvisional_neg_iff
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormalY : ∀ x : Y, IsIntegrallyClosed (Y.presheaf.stalk x))
    (f : Y ⟶ X) {D : QWeilDivisor Y} (hD : IsQCartier D) :
    IsNefOverProvisional f (-D) ↔
      ∀ C : ContractedCurve f,
        @qCartierAssociatedNormalizedDegree
          (X.residueField C.x) inferInstance Y C.C inferInstance
          inferInstance C.integral D hD C.i C.sC C.proper C.dimension_one ≤ 0 := by
  constructor
  · rintro ⟨hneg, hcurve⟩ C
    have h : 0 ≤ @qCartierAssociatedNormalizedDegree
        (X.residueField C.x) inferInstance Y C.C inferInstance
        inferInstance C.integral (-D) hD.neg C.i C.sC C.proper C.dimension_one :=
      hcurve C
    rw [@qCartierAssociatedNormalizedDegree_neg
      (X.residueField C.x) inferInstance Y C.C inferInstance
      inferInstance C.integral D hnormalY hD C.i C.sC C.proper C.dimension_one] at h
    exact neg_nonneg.mp h
  · intro hcurve
    refine ⟨hD.neg, ?_⟩
    intro C
    rw [@qCartierAssociatedNormalizedDegree_neg
      (X.residueField C.x) inferInstance Y C.C inferInstance
      inferInstance C.integral D hnormalY hD C.i C.sC C.proper C.dimension_one]
    exact neg_nonneg.mpr (hcurve C)

end Negativity
