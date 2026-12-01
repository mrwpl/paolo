import Negativity.FiniteMapDegreeSemanticImageCurveFinite
import Negativity.FiniteMapDegreeSemanticSign

/-! The finite map from a nonconstant contracted curve to its actual
scheme-theoretic fiber image has strictly positive generic field degree,
also in inseparable characteristic. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem ContractedCurve.toImage_functionField_degree_pos
    {Y X : Scheme.{u}} {f : Y ⟶ X} [IsSeparated f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)) :
    letI : IsIntegral C.C := C.integral
    letI : IsProper C.toFiber := C.toFiber_isProper
    letI : IsIntegral C.toFiber.image := C.image_isIntegral
    let hmap : C.toFiber.toImage.base (genericPoint C.C) =
      genericPoint C.toFiber.image :=
        map_genericPoint_of_isDominant C.toFiber.toImage
    letI : Algebra C.toFiber.image.functionField C.C.functionField :=
      dominantFunctionFieldAlgebra C.toFiber.toImage hmap
    0 < (Module.finrank C.toFiber.image.functionField C.C.functionField : ℚ) := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.toFiber := C.toFiber_isProper
  letI : IsIntegral C.toFiber.image := C.image_isIntegral
  letI : IsFinite C.toFiber.toImage :=
    C.toImage_isFinite_of_nonconstant hnonconstant
  let hmap : C.toFiber.toImage.base (genericPoint C.C) =
      genericPoint C.toFiber.image :=
    map_genericPoint_of_isDominant C.toFiber.toImage
  exact finiteDominant_functionField_degree_pos_global C.toFiber.toImage hmap

end Negativity
