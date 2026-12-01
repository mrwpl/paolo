import Negativity.FiniteMapDegreeSemanticImageCurveClosed
import Negativity.FiniteMapDegreeSemanticImageCurveSign
import Negativity.DegreeSemanticConstantImage
import Negativity.RelativeNef

/-! Relative nefness can be tested on genuine closed integral proper curves in
each residue-field fiber. Every nonconstant proper integral curve map factors
through its finite scheme-theoretic image, and constant maps have degree zero. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

/-- The conventional image-curve test: the curve is a closed subscheme of an
actual residue-field fiber, and every positive Cartier multiple has
nonnegative genuine normalized line-bundle degree. -/
def IsNefOverClosedFiberCurves
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (D : QWeilDivisor Y) : Prop :=
  IsQCartier D ∧
    ∀ C : ContractedCurve f, IsClosedImmersion C.toFiber →
      ∀ n : ℕ, 0 < n → ∀ P : CartierPresentation (n • D),
        0 ≤ @CartierPresentation.associatedNormalizedDegree
          (X.residueField C.x) inferInstance Y C.C inferInstance inferInstance
          C.integral (n • D) P C.i C.sC C.proper C.dimension_one / (n : ℚ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem isNefOver_iff_closedFiberCurves
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {f : Y ⟶ X} [IsSeparated f] [LocallyOfFiniteType f]
    (D : QWeilDivisor Y) :
    IsNefOver f D ↔ IsNefOverClosedFiberCurves f D := by
  constructor
  · rintro ⟨hD, hdeg⟩
    exact ⟨hD, fun C _ n hn P => hdeg C n hn P⟩
  rintro ⟨hD, hclosed⟩
  refine ⟨hD, ?_⟩
  intro C n hn P
  classical
  by_cases hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)
  · let I := C.imageCurve hnonconstant
    have hI : IsClosedImmersion I.toFiber :=
      C.imageCurve_toFiber_isClosedImmersion hnonconstant
    have hsign := C.degree_nonneg_iff_imageCurve hnonconstant n hn P
    exact hsign.mpr (hclosed I hI n hn P)
  · have hconst : ∀ c : C.C,
        C.i.base c = C.i.base (genericPoint C.C) := by
      intro c
      by_contra hc
      exact hnonconstant ⟨c, hc⟩
    have hzero := P.associatedNormalizedDegree_zero_of_constantImage
      C.i C.sC C.dimension_one (C.i.base (genericPoint C.C)) hconst
    simp [hzero]

end Negativity
