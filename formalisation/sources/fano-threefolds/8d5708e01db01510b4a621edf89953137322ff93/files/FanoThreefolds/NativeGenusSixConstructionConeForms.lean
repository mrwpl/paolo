import FanoThreefolds.NativeGenusSixConstructionConeRename
import FanoThreefolds.PanelBProposal

open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusSix

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Insert a vertex coordinate before the ten frozen Plücker coordinates. -/
noncomputable def coneQuadric (k : Type u) [Field k] (i : Fin 5) : polyGrading k 10 2 :=
  Cone.renameQuadric (PanelB.pluckerQuadrics k i)

end FanoThreefolds.PanelE.GenusSix
