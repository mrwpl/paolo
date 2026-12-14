import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleLocallyNoetherian
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Unit 43: extension of Picard classes across the complement of an open (Tag 0BD9)

On a locally Noetherian scheme whose local rings outside an open `U` are factorial, every Picard
class of `U` is the restriction of a Picard class of the whole scheme. A scheme smooth over the
spectrum of a regular Noetherian ring has regular, hence factorial, local rings.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- **Tag 0BD9 on Picard groups.** -/
theorem surjective_pullbackPicardHom_opens₄₃ {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (U : Y.Opens) (hUFD : ∀ x : Y, x ∉ U → UniqueFactorizationMonoid (Y.presheaf.stalk x)) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom U.ι) := by
  intro c
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq U.toScheme.presheaf
    U.toScheme.ringCatIsSheaf c
  haveI : AlgebraicGeometry.SheafOfModules.IsInvertible U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property L :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL
  obtain ⟨M, hM, ⟨iso⟩⟩ := exists_isInvertible_pullback_iso_of_isLocallyNoetherian U L hUFD
  have hM' : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hM
  refine ⟨Y.picardClass M hM', ?_⟩
  refine (Stacks.SheafOfModules.pullbackPicardHom_picardClass U.ι M hM').trans ?_
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨iso.symm⟩

/-- A scheme smooth over the spectrum of a regular ring has factorial local rings. -/
theorem uniqueFactorizationMonoid_stalk_of_smooth₄₃ {R : Type u} [CommRing R] [IsRegularRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Smooth f] (y : Y) :
    UniqueFactorizationMonoid (Y.presheaf.stalk y) := by
  have hreg : IsRegular Y := isRegular_of_smooth_over_regular f
  have := hreg.isRegularLocalRing_stalk y
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

/-- **Extension of Picard classes over a smooth scheme over a regular Noetherian ring.** -/
theorem surjective_pullbackPicardHom_of_smooth₄₃ {R : Type u} [CommRing R] [IsRegularRing R]
    [IsNoetherianRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Smooth f] (U : Y.Opens) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom U.ι) := by
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  exact surjective_pullbackPicardHom_opens₄₃ U
    (fun y _ => uniqueFactorizationMonoid_stalk_of_smooth₄₃ f y)

end FanoThreefolds.PanelF.Claude20261208
