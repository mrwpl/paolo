import FanoThreefolds.PanelGRegularCutTarget
import FanoThreefolds.NativeGenusSixConstructionConeForms

open AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The five equations in polynomial projective ten-space. -/
noncomputable def coneIdeal (k : Type u) [Field k] :
    (AlgebraicGeometry.Proj (polyGrading k 10)).IdealSheafData :=
  let equations : Fin 5 → (AlgebraicGeometry.Proj (polyGrading k 10)).IdealSheafData :=
    fun i => PanelG.RegularCut.equationIdeal (k := k) (N := 10) (a := 2) (coneQuadric k i)
  iSup equations

/-- The three supplied linear equations in the same ambient projective space. -/
noncomputable def linearIdeal {k : Type u} [Field k] (L : Fin 3 → polyGrading k 10 1) :
    (AlgebraicGeometry.Proj (polyGrading k 10)).IdealSheafData :=
  let equations : Fin 3 → (AlgebraicGeometry.Proj (polyGrading k 10)).IdealSheafData :=
    fun i => PanelG.RegularCut.equationIdeal (k := k) (N := 10) (a := 1) (L i)
  iSup equations

end FanoThreefolds.PanelE.GenusSix
