import Negativity.FiniteMapDegreeSemanticImageCurveInstance
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The contracted image curve sits as the actual closed scheme-theoretic
subscheme of the residue-field fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

theorem ContractedCurve.imageCurve_toFiber_eq_imageι
    {Y X : Scheme.{u}} {f : Y ⟶ X}
    [IsSeparated f] [LocallyOfFiniteType f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)) :
    (C.imageCurve hnonconstant).toFiber = C.toFiber.imageι := by
  apply pullback.hom_ext
  · rw [(C.imageCurve hnonconstant).toFiber_fst]
    rfl
  · rw [(C.imageCurve hnonconstant).toFiber_snd]
    rfl

theorem ContractedCurve.imageCurve_toFiber_isClosedImmersion
    {Y X : Scheme.{u}} {f : Y ⟶ X}
    [IsSeparated f] [LocallyOfFiniteType f]
    (C : ContractedCurve f)
    (hnonconstant : ∃ c : C.C,
      C.i.base c ≠ C.i.base (genericPoint C.C)) :
    IsClosedImmersion (C.imageCurve hnonconstant).toFiber := by
  letI : IsProper C.toFiber := C.toFiber_isProper
  rw [C.imageCurve_toFiber_eq_imageι hnonconstant]
  change IsClosedImmersion C.toFiber.ker.subschemeι
  letI : IsPreimmersion C.toFiber.ker.subschemeι := inferInstance
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  exact isClosed_closure

end Negativity
