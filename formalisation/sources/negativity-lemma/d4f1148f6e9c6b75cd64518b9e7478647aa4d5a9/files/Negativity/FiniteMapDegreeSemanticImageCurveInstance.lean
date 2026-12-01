import Negativity.FiniteMapDegreeSemanticFiberImageCurve

/-! A nonconstant contracted curve has a genuine one-dimensional integral
proper scheme-theoretic image inside its residue-field fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace Negativity

universe u

theorem ContractedCurve.image_overFiber
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.imageToY ≫ f = C.imageStructure ≫ X.fromSpecResidueField C.x := by
  unfold imageToY imageStructure
  rw [Category.assoc, Category.assoc, pullback.condition]

def ContractedCurve.imageCurve
    {Y X : Scheme.{u}} {f : Y ⟶ X}
    [IsSeparated f] [LocallyOfFiniteType f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)) : ContractedCurve f where
  x := C.x
  C := C.toFiber.image
  i := C.imageToY
  sC := C.imageStructure
  integral := C.image_isIntegral
  dimension_one := C.image_dimension_one_of_nonconstant hnonconstant
  proper := C.imageStructure_isProper
  overFiber := C.image_overFiber

theorem ContractedCurve.toImage_imageCurve_i
    {Y X : Scheme.{u}} {f : Y ⟶ X}
    [IsSeparated f] [LocallyOfFiniteType f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)) :
    C.toFiber.toImage ≫ (C.imageCurve hnonconstant).i = C.i :=
  C.toImage_imageToY

end Negativity
