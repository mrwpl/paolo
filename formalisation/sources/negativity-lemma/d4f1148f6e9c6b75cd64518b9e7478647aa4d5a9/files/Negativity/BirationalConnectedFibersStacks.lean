import Negativity.SurfaceExceptionalRelativeNormalizationIso
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.ConnectedFibres

/-!
Proper birational morphisms onto a normal integral target have geometrically
connected fibers. The new input is the pinned Stacks formalization of Stein
factorization; our existing theorem identifies its relative normalization with
the normal target. No connectedness or formal-functions hypothesis is added.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MorphismProperty

namespace Negativity

universe u

theorem birational_geometricallyConnected_fibers
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f) :
    GeometricallyConnected f := by
  letI : IsIso f.fromNormalization :=
    birational_fromNormalization_isIso hnormal f hf
  have hgc : GeometricallyConnected f.toNormalization :=
    Stacks.SteinFactorization.geometricallyConnected_toNormalization_of_isProper f
  have hresp : MorphismProperty.RespectsIso @GeometricallyConnected :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hcomp : GeometricallyConnected (f.toNormalization ≫ f.fromNormalization) :=
    (MorphismProperty.cancel_right_of_respectsIso @GeometricallyConnected
      f.toNormalization f.fromNormalization).mpr hgc
  rwa [f.toNormalization_fromNormalization] at hcomp

theorem birational_preconnected_fibers
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f) :
    ∀ x : X, PreconnectedSpace (f.fiber x) := by
  letI : GeometricallyConnected f :=
    birational_geometricallyConnected_fibers hnormal f hf
  intro x
  infer_instance

end Negativity
