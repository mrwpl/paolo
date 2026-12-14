import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

/-- Smoothness over the original perfect field descends along the flat surjective
projection. The regular local rings of the source test regularity of every target stalk. -/
theorem smooth_base_of_flat_surjective {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} (π : X ⟶ Y) [Flat π] [Surjective π]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [Smooth (π ≫ q)] : Smooth q := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  apply smooth_of_isRegular_over_perfectField q
  apply ((isRegular_tfae Y).out 2 1 rfl rfl).mp
  refine ⟨inferInstance, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := π.surjective y
  let R := Y.presheaf.stalk (π x)
  let S := X.presheaf.stalk x
  letI : Algebra R S := (π.stalkMap x).hom.toAlgebra
  letI : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (π.stalkMap x).hom)
  letI : Module.Flat R S := Flat.stalkMap π x
  letI : IsRegularLocalRing S := isRegularLocalRing_stalk_of_smooth_over_field (π ≫ q) x
  exact IsRegularLocalRing.of_flat_of_isLocalHom (R := R) S

end FanoThreefolds.PanelE.GenusSix.DirectionChart
