import Negativity.FiniteMapDegreeSemanticImageIntegral
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
The reduced integral scheme-theoretic closure of a point in the actual
residue-field fiber of a proper morphism. For an exceptional prime on a
surface, the remaining geometric task is to prove that this closed
subscheme has dimension one; no dimension claim is made here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

/-- Scheme-theoretic closure, inside the fiber over `f y`, of the point
corresponding to `y`. -/
abbrev fiberPointClosure {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) : Scheme.{u} :=
  (f.asFiberHom y).image

/-- The canonical map from the point closure into the original scheme. -/
def fiberPointClosureToY {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    fiberPointClosure f y ⟶ Y :=
  (f.asFiberHom y).imageι ≫ f.fiberι (f y)

/-- The structure morphism of the closure over the residue field of its image. -/
def fiberPointClosureStructure {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    fiberPointClosure f y ⟶ Spec (X.residueField (f y)) :=
  (f.asFiberHom y).imageι ≫ f.fiberToSpecResidueField (f y)

theorem fiberPointClosure_isIntegral
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (y : Y) :
    IsIntegral (fiberPointClosure f y) := by
  haveI : IsProper (f.fiberToSpecResidueField (f y)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField (f y))) inferInstance
  letI : QuasiSeparatedSpace (f.fiber (f y)) :=
    quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField (f y))
  exact integral_schemeTheoreticImage (f.asFiberHom y)

theorem fiberPointClosureStructure_isProper
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (y : Y) :
    IsProper (fiberPointClosureStructure f y) := by
  haveI : IsProper (f.fiberToSpecResidueField (f y)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField (f y))) inferInstance
  unfold fiberPointClosureStructure
  infer_instance

theorem fiberPointClosure_overFiber
    {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    fiberPointClosureToY f y ≫ f =
      fiberPointClosureStructure f y ≫ X.fromSpecResidueField (f y) := by
  unfold fiberPointClosureToY fiberPointClosureStructure
  rw [Category.assoc, Category.assoc, f.fiber_fac]

theorem fiberPointClosure_range_in_fiber
    {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    Set.range (fiberPointClosureToY f y) ⊆ f ⁻¹' {f y} := by
  intro z hz
  rcases hz with ⟨p, rfl⟩
  have h := congrArg (fun g : fiberPointClosure f y ⟶ X => g.base p)
    (fiberPointClosure_overFiber f y)
  change f ((fiberPointClosureToY f y) p) = f y
  simpa only [Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] using h

end Negativity
