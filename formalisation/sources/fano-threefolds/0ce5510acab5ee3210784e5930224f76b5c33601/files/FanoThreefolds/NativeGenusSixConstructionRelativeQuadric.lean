import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistSectionRing
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u

namespace FanoThreefolds.PanelE.GenusSix.RelativeQuadric

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Global sections as the actual abelian group evaluated at the top open. -/
noncomputable abbrev sections {Y : Scheme.{u}} (M : Y.Modules) : Ab.{u} :=
  (Scheme.Modules.presheaf M).obj (op (⊤ : Y.Opens))

variable {k : Type u} [Field k] {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 10))

/-- The pullback of O(2) along the supplied morphism. -/
noncomputable abbrev line : Y.Modules :=
  (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k 10) (2 : ℤ))

/-- Pullback of the polynomial's degree-two section via the map on abelian groups. -/
noncomputable def restrict (Q : polyGrading k 10 2) : sections (line i) :=
  let M : (AlgebraicGeometry.Proj (polyGrading k 10)).Modules := twistingSheaf (polyGrading k 10) (2 : ℤ)
  let t : sections M := degreeSection (polyGrading k 10) 2 Q
  let f : sections M ⟶ sections (line i) := AlgebraicGeometry.pullbackGlobalSections i M
  f t

/-- Give the precise invertibility witness required by the Cartier zero-scheme API. -/
def lineInvertible :
    AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property (line i) :=
  let P : Scheme.{u} := AlgebraicGeometry.Proj (polyGrading k 10)
  let M : P.Modules := twistingSheaf (polyGrading k 10) (2 : ℤ)
  let hM : Stacks.Ample.IsInvertibleModule P M :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k 10) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 10) 2
  @Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback Y P i M hM

/-- The zero scheme of the supplied section on Y with every argument specified. -/
noncomputable def ideal (q : sections (line i)) : Y.IdealSheafData :=
  @AlgebraicGeometry.zeroScheme Y (line i) (lineInvertible i) q

end FanoThreefolds.PanelE.GenusSix.RelativeQuadric
