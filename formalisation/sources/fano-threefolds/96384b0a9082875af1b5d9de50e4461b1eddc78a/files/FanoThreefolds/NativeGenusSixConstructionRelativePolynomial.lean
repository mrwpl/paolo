import FanoThreefolds.NativeGenusSixConstructionCoordinatePlane
import FanoThreefolds.NativeGenusSixConstructionPlaneDirections
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

/-- The supplied relative quadric on the actual plane has a homogeneous
quadratic equation on P⁷, with precisely its pulled-back section and ideal. -/
theorem polynomial_of_relative_quadric (L : Fin 3 → One k 10) (Q : QuadraticSection L)
    (e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme)
    (a : (Scheme.Modules.pullback e.hom).obj (RelativeQuadric.line (linearIdeal L).subschemeι) ≅
      twistingSheaf (polyGrading k 7) (2 : ℤ)) :
    ∃ F : polyGrading k 7 2, degreeSection (polyGrading k 7) 2 F =
      Scheme.Modules.Hom.app a.hom ⊤ (pullbackGlobalSections e.hom
        (RelativeQuadric.line (linearIdeal L).subschemeι) Q) ∧
      (quadricIdeal L Q).comap e.hom = PanelG.RegularCut.equationIdeal F := by
  let P := AlgebraicGeometry.Proj (polyGrading k 7)
  let V := (linearIdeal L).subscheme
  let M := RelativeQuadric.line (linearIdeal L).subschemeι
  let T : P.Modules := twistingSheaf (polyGrading k 7) (2 : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible V.sheaf.obj V.ringCatSheaf.property M :=
    RelativeQuadric.lineInvertible (linearIdeal L).subschemeι
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
    @FanoThreefolds.recognitionDivisorInvertible P T (PanelG.RegularCut.cutBaseInvertible k 7 2)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property
      ((Scheme.Modules.pullback e.hom).obj M) := Stacks.Divisors.pullback_isInvertible e.hom M
  let t := Scheme.Modules.Hom.app a.hom ⊤ (pullbackGlobalSections e.hom M Q)
  obtain ⟨F, pin⟩ := Stacks.ProjectiveSpace.Cohomology.surjective_degreeSection k 7 2 t
  refine ⟨F, pin, ?_⟩
  exact (Stacks.Divisors.zeroScheme_pullback e.hom M Q).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso a (pullbackGlobalSections e.hom M Q)).symm.trans
      (congrArg (fun w : Γ(T, ⊤) => AlgebraicGeometry.zeroScheme P T w) pin.symm))

/-- One field, one quotient of the direction coordinates, and one
identification for the original plane, its given quadratic section, and its
closed quadratic subscheme. -/
theorem exists_special_plane_quadric_coordinates (L : Fin 3 → One k 10) (Q : QuadraticSection L)
    (ind : LinearIndependent k L) (inPlane : Vertex.point k ∈ (linearIdeal L).support) :
    ∃ (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
      (e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme)
      (a : (Scheme.Modules.pullback e.hom).obj (RelativeQuadric.line (linearIdeal L).subschemeι) ≅
        twistingSheaf (polyGrading k 7) (2 : ℤ)) (F : polyGrading k 7 2),
      e.hom ≫ (linearIdeal L).subschemeι = embedding (extendRows b) (extendRows_span b hb) ∧
      e.hom ≫ ((linearIdeal L).subschemeι ≫ projToSpecCoeff k 10) = projToSpecCoeff k 7 ∧
      degreeSection (polyGrading k 7) 2 F = Scheme.Modules.Hom.app a.hom ⊤
        (pullbackGlobalSections e.hom (RelativeQuadric.line (linearIdeal L).subschemeι) Q) ∧
      (quadricIdeal L Q).comap e.hom = PanelG.RegularCut.equationIdeal F := by
  obtain ⟨M, im, agree⟩ := exists_independent_direction_forms L ind inPlane
  obtain ⟨b, hb, _, kernel⟩ := exists_marked_plane_substitution M L im ind agree
  obtain ⟨e, triangle, base, twists⟩ := plane_iso_of_marked_quotient L b hb kernel
  obtain ⟨a⟩ := twists 2
  obtain ⟨F, pin, cut⟩ := polynomial_of_relative_quadric L Q e a
  exact ⟨b, hb, e, a, F, triangle, base, pin, cut⟩

end FanoThreefolds.PanelE.GenusSix.Coordinates
