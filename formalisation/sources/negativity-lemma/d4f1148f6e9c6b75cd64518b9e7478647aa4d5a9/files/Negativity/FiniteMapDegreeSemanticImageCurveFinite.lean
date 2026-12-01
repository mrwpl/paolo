import Negativity.FiniteMapDegreeSemanticImageCurveInstance
import Negativity.CurveFiniteFibers
import Negativity.DegreeProperCurveNoetherian

/-! A nonconstant contracted curve maps finitely and dominantly to its
integral scheme-theoretic image inside the actual residue-field fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem ContractedCurve.toImage_isFinite_of_nonconstant
    {Y X : Scheme.{u}} {f : Y ⟶ X} [IsSeparated f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)) :
    IsFinite C.toFiber.toImage := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.sC := C.proper
  letI : IsNoetherian C.C := C.isNoetherian
  letI : IsIntegral C.toFiber.image := C.image_isIntegral
  letI : IsProper C.toFiber := C.toFiber_isProper
  letI : IsProper C.toFiber.toImage := proper_to_schemeTheoreticImage C.toFiber
  have hgen : C.toFiber.toImage.base (genericPoint C.C) =
      genericPoint C.toFiber.image :=
    map_genericPoint_of_isDominant C.toFiber.toImage
  exact isFinite_of_dominant_proper_curves
    C.dimension_one (C.image_dimension_one_of_nonconstant hnonconstant)
    C.toFiber.toImage hgen

end Negativity
