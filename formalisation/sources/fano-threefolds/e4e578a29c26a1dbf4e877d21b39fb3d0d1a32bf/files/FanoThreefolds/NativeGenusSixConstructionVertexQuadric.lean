import FanoThreefolds.NativeGenusSixConstructionPlaneQuadric
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix

/-- A section of an invertible sheaf imposes one equation in each ambient
local ring, including where its coordinate is a zero divisor. -/
theorem zeroScheme_stalk_principal {Y : Scheme.{u}} (M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    (q : (Scheme.Modules.presheaf M).obj (op (⊤ : Y.Opens))) (y : Y) :
    ∃ g : Y.presheaf.stalk y, AlgebraicGeometry.IdealSheafData.stalk
      (AlgebraicGeometry.zeroScheme Y M q) y = Ideal.span {g} := by
  obtain ⟨V, inside, _, ⟨b⟩⟩ := AlgebraicGeometry.exists_affineOpen_dualBasisOne_of_isInvertible
    M y (show y ∈ (⊤ : Y.Opens) from trivial)
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ y V inside,
    AlgebraicGeometry.zeroScheme_ideal_eq_span_evalAt M q V b, Ideal.map_span, Set.image_singleton]
  exact ⟨_, rfl⟩

/-- The relative quadric supplied on the actual plane has a principal local
kernel; this does not require extending the section to projective ten-space. -/
theorem planeQuadric_stalk_principal {k : Type u} [Field k]
    (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L)
    (y : (quadricIdeal L Q).subscheme) :
    ∃ g : (linearIdeal L).subscheme.presheaf.stalk ((quadricIdeal L Q).subschemeι y),
      RingHom.ker ((quadricIdeal L Q).subschemeι.stalkMap y).hom = Ideal.span {g} := by
  let i := (linearIdeal L).subschemeι
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible (linearIdeal L).subscheme.sheaf.obj
      (linearIdeal L).subscheme.ringCatSheaf.property (RelativeQuadric.line i) :=
    RelativeQuadric.lineInvertible i
  rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion
    (quadricIdeal L Q).subschemeι y, Scheme.IdealSheafData.ker_subschemeι]
  exact zeroScheme_stalk_principal (RelativeQuadric.line i) Q ((quadricIdeal L Q).subschemeι y)

end FanoThreefolds.PanelE.GenusSix
