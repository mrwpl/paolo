import FanoThreefolds.NativeGenusSixConstructionConeIdeals
import FanoThreefolds.NativeGenusSixConstructionRelativeQuadric

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] (L : Fin 3 → polyGrading k 10 1)

/-- Quadratic sections on the literal three-hyperplane plane. -/
noncomputable abbrev QuadraticSection : Ab.{u} :=
  RelativeQuadric.sections
    (RelativeQuadric.line (k := k) (Y := (linearIdeal L).subscheme) (linearIdeal L).subschemeι)

noncomputable def restrictQuadric (Q : polyGrading k 10 2) : QuadraticSection L :=
  RelativeQuadric.restrict (k := k) (Y := (linearIdeal L).subscheme) (linearIdeal L).subschemeι Q

noncomputable def quadricIdeal (Q : QuadraticSection L) : (linearIdeal L).subscheme.IdealSheafData :=
  RelativeQuadric.ideal (k := k) (Y := (linearIdeal L).subscheme) (linearIdeal L).subschemeι Q

end FanoThreefolds.PanelE.GenusSix
