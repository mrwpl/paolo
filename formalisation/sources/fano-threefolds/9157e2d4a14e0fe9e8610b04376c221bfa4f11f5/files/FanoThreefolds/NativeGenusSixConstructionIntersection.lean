import FanoThreefolds.NativeGenusSixConstructionPlaneQuadric

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Intersect an ambient closed subscheme with the image of a composite. -/
private noncomputable def imageIntersection {T P Z : Scheme.{u}} (C : Z.IdealSheafData)
    (a : T ⟶ P) (b : P ⟶ Z) : Z.IdealSheafData :=
  C ⊔ (a ≫ b).ker

/-- The inclusive ordinary and special Gushel–Mukai model. -/
noncomputable def sectionIdeal {k : Type u} [Field k] (L : Fin 3 → polyGrading k 10 1)
    (Q : QuadraticSection L) : (AlgebraicGeometry.Proj (polyGrading k 10)).IdealSheafData :=
  let V : (AlgebraicGeometry.Proj (polyGrading k 10)).IdealSheafData := linearIdeal L
  let D : V.subscheme.IdealSheafData := quadricIdeal L Q
  imageIntersection (T := D.subscheme) (P := V.subscheme)
    (Z := AlgebraicGeometry.Proj (polyGrading k 10)) (coneIdeal k) D.subschemeι V.subschemeι

end FanoThreefolds.PanelE.GenusSix
