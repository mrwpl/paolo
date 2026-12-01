import Negativity.FiniteMapDegreeSemanticFiberImageProper

/-! The nonconstant image of a contracted curve is a genuine proper
integral curve inside the residue-field fiber, with its induced map to Y. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace Negativity

universe u

def ContractedCurve.imageToY
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.toFiber.image ⟶ Y :=
  C.toFiber.imageι ≫ pullback.fst f (X.fromSpecResidueField C.x)

theorem ContractedCurve.toImage_imageToY
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.toFiber.toImage ≫ C.imageToY = C.i := by
  unfold imageToY
  rw [← Category.assoc, C.toFiber.toImage_imageι, C.toFiber_fst]

theorem ContractedCurve.image_isIntegral
    {Y X : Scheme.{u}} {f : Y ⟶ X} [IsSeparated f]
    (C : ContractedCurve f) : IsIntegral C.toFiber.image := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.toFiber := C.toFiber_isProper
  exact integral_schemeTheoreticImage C.toFiber

theorem ContractedCurve.image_dimension_one_of_nonconstant
    {Y X : Scheme.{u}} {f : Y ⟶ X} [IsSeparated f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)) :
    Order.krullDim C.toFiber.image = 1 := by
  letI : IsIntegral C.C := C.integral
  letI : IsProper C.toFiber := C.toFiber_isProper
  apply proper_schemeTheoreticImage_krullDim_eq_one_of_nonconstant
    C.toFiber C.dimension_one
  obtain ⟨c, hc⟩ := hnonconstant
  refine ⟨c, ?_⟩
  intro heq
  apply hc
  have h := congrArg (pullback.fst f (X.fromSpecResidueField C.x)).base heq
  simpa only [← Scheme.Hom.comp_apply, C.toFiber_fst] using h

end Negativity
