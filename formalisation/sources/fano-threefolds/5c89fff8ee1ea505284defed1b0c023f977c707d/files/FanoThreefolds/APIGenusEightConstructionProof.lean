import FanoThreefolds.APIGenusEightConstructionUnit38
import FanoThreefolds.APIGenusEightConstructionUnit45

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight

attribute [local instance] MvPolynomial.gradedAlgebra Frame.ambientInv
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- Invariants of the supplied smooth threefold cut out by the Plücker equations
and the five specified linear forms. -/
theorem genusEightConstructionStatement_proved : GenusEightConstructionStatement.{u} := by
  intro k _ _ _ X j _ L _ ker sm dim
  apply Frame.model_of_cube j L ker sm dim
  have degree := Frame.regular_power L (d := 3) rfl j
    (ker.trans (Frame.cutIdeal_eq_sectionIdeal L).symm) sm dim
  exact (PanelG.RegularCut.intersectionNumber_restricted_source (projToSpecCoeff k 14) j 3 dim.le
    (fun _ => twistingSheaf (polyGrading k 14) 1)).symm.trans
    (degree.trans (TestSlice.ambient_degree_fourteen k))

end FanoThreefolds.PanelE.API20261208.GenusEight
