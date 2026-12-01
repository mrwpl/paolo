import Negativity.FiniteMapDegreeSemanticNormalizationQSign
import Negativity.FiniteMapDegreeSemanticImageCurveFinite

/-! The finite map from a nonconstant contracted curve to its proper integral
scheme-theoretic image inside the actual residue-field fiber preserves and
reflects the sign of every Q-Cartier curve degree. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem ContractedCurve.degree_nonneg_iff_imageCurve
    {Y X : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {f : Y ⟶ X} [IsSeparated f] [LocallyOfFiniteType f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C))
    {D : QWeilDivisor Y} (n : ℕ) (hn : 0 < n)
    (P : CartierPresentation (n • D)) :
    let I := C.imageCurve hnonconstant
    0 ≤ @CartierPresentation.associatedNormalizedDegree
        (X.residueField C.x) inferInstance Y C.C inferInstance inferInstance C.integral
        (n • D) P C.i C.sC C.proper C.dimension_one / (n : ℚ) ↔
      0 ≤ @CartierPresentation.associatedNormalizedDegree
        (X.residueField C.x) inferInstance Y I.C inferInstance inferInstance I.integral
        (n • D) P I.i I.sC I.proper I.dimension_one / (n : ℚ) := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  let I := C.imageCurve hnonconstant
  letI : IsIntegral I.C := I.integral
  letI : IsProper I.sC := I.proper
  letI : IsIntegral C.toFiber.image := C.image_isIntegral
  letI : IsProper C.toFiber := C.toFiber_isProper
  letI : IsDominant C.toFiber.toImage := inferInstance
  letI : IsProper C.imageStructure := C.imageStructure_isProper
  let g := C.toFiber.toImage
  letI : IsFinite g := C.toImage_isFinite_of_nonconstant hnonconstant
  have hg : g.base (genericPoint C.C) = genericPoint I.C := by
    exact map_genericPoint_of_isDominant C.toFiber.toImage
  have hsign := P.associatedNormalizedDegree_qIndex_nonneg_iff_singularTarget
    n hn g C.imageToY C.imageStructure hg C.dimension_one
      (C.image_dimension_one_of_nonconstant hnonconstant)
  have hi : g ≫ C.imageToY = C.i := C.toImage_imageToY
  have hs : g ≫ C.imageStructure = C.sC := C.toImage_imageStructure
  simpa only [I, ContractedCurve.imageCurve, hi, hs] using hsign

end Negativity
