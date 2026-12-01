import Negativity.FiniteMapDegreeSemanticFiberImage
import Negativity.FiniteMapDegreeSemanticImageSurjective
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The scheme-theoretic image of a contracted curve inside its actual
residue-field fiber is proper over that residue field. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

def ContractedCurve.imageStructure
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.toFiber.image ⟶ Spec (X.residueField C.x) :=
  C.toFiber.imageι ≫ pullback.snd f (X.fromSpecResidueField C.x)

theorem ContractedCurve.toImage_imageStructure
    {Y X : Scheme.{u}} {f : Y ⟶ X} (C : ContractedCurve f) :
    C.toFiber.toImage ≫ C.imageStructure = C.sC := by
  unfold imageStructure
  rw [← Category.assoc, C.toFiber.toImage_imageι, C.toFiber_snd]

theorem ContractedCurve.imageStructure_isProper
    {Y X : Scheme.{u}} {f : Y ⟶ X}
    [IsSeparated f] [LocallyOfFiniteType f]
    (C : ContractedCurve f) : IsProper C.imageStructure := by
  letI : IsProper C.sC := C.proper
  letI : IsProper C.toFiber := C.toFiber_isProper
  letI : Surjective C.toFiber.toImage :=
    ⟨proper_to_schemeTheoreticImage_surjective C.toFiber⟩
  have hcomp : UniversallyClosed (C.toFiber.toImage ≫ C.imageStructure) := by
    rw [C.toImage_imageStructure]
    infer_instance
  haveI : UniversallyClosed C.imageStructure :=
    UniversallyClosed.of_comp_surjective C.toFiber.toImage C.imageStructure
  haveI : IsSeparated C.imageStructure := by
    unfold imageStructure
    infer_instance
  haveI : LocallyOfFiniteType C.imageStructure := by
    unfold imageStructure
    infer_instance
  exact ⟨⟩

end Negativity
