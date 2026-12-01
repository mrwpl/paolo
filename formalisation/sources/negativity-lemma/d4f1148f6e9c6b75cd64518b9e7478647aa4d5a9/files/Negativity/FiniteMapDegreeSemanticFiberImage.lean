import Negativity.FiniteMapDegreeSemanticImageDimension
import Negativity.ContractedCurve
import Mathlib.AlgebraicGeometry.Limits

/-! A contracted curve maps to the actual fiber over its base point.
When the ambient morphism is separated, this fiber map is proper,
even when the base point is not closed. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

def ContractedCurve.toFiber
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.C ⟶ pullback f (X.fromSpecResidueField C.x) :=
  pullback.lift C.i C.sC C.overFiber

theorem ContractedCurve.toFiber_fst
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.toFiber ≫ pullback.fst f (X.fromSpecResidueField C.x) = C.i := by
  simp [ContractedCurve.toFiber]

theorem ContractedCurve.toFiber_snd
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.toFiber ≫ pullback.snd f (X.fromSpecResidueField C.x) = C.sC := by
  simp [ContractedCurve.toFiber]

theorem ContractedCurve.toFiber_isProper
    {Y X : Scheme.{u}} {f : Y ⟶ X} [IsSeparated f]
    (C : ContractedCurve f) : IsProper C.toFiber := by
  letI : IsProper C.sC := C.proper
  have hcomp : IsProper
      (C.toFiber ≫ pullback.snd f (X.fromSpecResidueField C.x)) := by
    rw [C.toFiber_snd]
    infer_instance
  exact IsProper.of_comp C.toFiber (pullback.snd f (X.fromSpecResidueField C.x))

end Negativity
