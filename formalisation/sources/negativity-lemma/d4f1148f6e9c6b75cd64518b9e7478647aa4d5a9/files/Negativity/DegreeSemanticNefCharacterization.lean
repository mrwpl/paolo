import Negativity.RelativeNef
import Negativity.DegreeSemanticNormalizedEqualsSigned

/-! Relative nefness is exactly nonnegativity of the actual signed
associated-sheaf rational-section degree on every contracted proper
integral curve, for every positive Cartier multiple. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem isNefOver_iff_signedCartier_degree
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (D : QWeilDivisor Y) :
    IsNefOver f D ↔
      IsQCartier D ∧
        ∀ C : ContractedCurve f,
          letI : IsIntegral C.C := C.integral
          letI : IsProper C.sC := C.proper
          letI : IsNoetherian C.C := C.isNoetherian
          ∀ n : ℕ, 0 < n → ∀ P : CartierPresentation (n • D),
            0 ≤ @CartierPresentation.associatedRationalSectionDegreeFrom
              (X.residueField C.x) inferInstance Y C.C inferInstance
              inferInstance C.integral C.isNoetherian (n • D) P C.i
              C.sC C.proper (C.i.base (genericPoint C.C))
              (P.mem_chart _) / (n : ℚ) := by
  constructor
  · rintro ⟨hD, hnef⟩
    refine ⟨hD, ?_⟩
    intro C
    letI : IsIntegral C.C := C.integral
    letI : IsProper C.sC := C.proper
    letI : IsNoetherian C.C := C.isNoetherian
    intro n hn P
    have h := hnef C n hn P
    have hEq := @CartierPresentation.associatedNormalizedDegree_eq_signedCurveDegree
      (X.residueField C.x) inferInstance C.C Y C.integral inferInstance
      inferInstance (n • D) P C.i C.sC C.proper C.dimension_one
    dsimp only at hEq
    rw [hEq] at h
    exact h
  · rintro ⟨hD, hnef⟩
    refine ⟨hD, ?_⟩
    intro C n hn P
    letI : IsIntegral C.C := C.integral
    letI : IsProper C.sC := C.proper
    letI : IsNoetherian C.C := C.isNoetherian
    have h := hnef C n hn P
    have hEq := @CartierPresentation.associatedNormalizedDegree_eq_signedCurveDegree
      (X.residueField C.x) inferInstance C.C Y C.integral inferInstance
      inferInstance (n • D) P C.i C.sC C.proper C.dimension_one
    dsimp only at hEq
    rw [hEq]
    exact h

end Negativity
