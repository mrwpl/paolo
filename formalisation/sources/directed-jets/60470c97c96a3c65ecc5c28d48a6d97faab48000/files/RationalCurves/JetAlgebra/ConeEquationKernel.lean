import RationalCurves.JetAlgebra.GlobalConeCoefficients
import RationalCurves.ConePoints

/-! Each actual chosen homogeneous cone equation vanishes scheme-
theoretically on the actual cone, and after any map into that cone.
This is the zero-scheme input for the coordinate-function equation
comparison; that scalar comparison is still a separate obligation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

theorem fullCone_equation_ideal_le_kernel (j : (fullJetData X).equations.ι) :
    Scheme.idealSheafOfSection _ (homogeneousEquationSection (fullConeLine X) (fullJetData X).N
      ((fullJetData X).equations.F j) ((fullJetData X).equations.homogeneous j)) ≤
        (Cone.inclusion (fullJetData X).equations).ker := by
  change _ ≤ (Cone.ideal (fullJetData X).equations).subschemeι.ker
  rw [Scheme.IdealSheafData.ker_subschemeι]
  dsimp only [Cone.ideal]
  exact le_iSup (fun a : (fullJetData X).equations.ι =>
    Scheme.idealSheafOfSection _ (homogeneousEquationSection (fullConeLine X) (fullJetData X).N
      ((fullJetData X).equations.F a) ((fullJetData X).equations.homogeneous a))) j

theorem fullCone_equation_ideal_le_kernel_of_map {Y : Scheme.{u}}
    (g : Y ⟶ (Cone.Z (fullJetData X).equations).left) (j : (fullJetData X).equations.ι) :
    Scheme.idealSheafOfSection _ (homogeneousEquationSection (fullConeLine X) (fullJetData X).N
      ((fullJetData X).equations.F j) ((fullJetData X).equations.homogeneous j)) ≤
        (g ≫ Cone.inclusion (fullJetData X).equations).ker :=
  (fullCone_equation_ideal_le_kernel X j).trans (g.le_ker_comp _)

end
end RationalCurves.JetAlgebra
