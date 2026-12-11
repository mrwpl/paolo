import FanoThreefolds.NativeGenusNineConstructionSliceNumber
import FanoThreefolds.NativeGenusNineConstructionSectionDegree

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (power)
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] [CharZero k]


theorem ambient_degree_sixteen [IsAlgClosed k] : LinearAmbient.degree k = 16 := by
  obtain ⟨sm,dim⟩ := smooth_test_slice k
  let rows := LinearAmbient.liftForm ∘ rowForms k
  have kernel : (inclusion k).ker = LinearAmbient.cutFamily rows := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    unfold sliceIdeal LinearAmbient.cutFamily
    congr 1
    apply congrArg iSup
    funext i
    exact (LinearAmbient.liftForm_ideal (rowForms k i)).symm
  exact (LinearAmbient.degree_on_section (inclusion k) rows kernel (d := 0) rfl sm dim).symm.trans
    (degree_of_slice k dim.le)

end FanoThreefolds.PanelE.GenusNine.TestSlice
