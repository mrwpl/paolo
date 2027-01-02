import RationalCurves.JetAlgebra.ConeEquationKernel
import RationalCurves.JetAlgebra.ConeFunctionGenerators
import RationalCurves.JetAlgebra.TotalSpaceScaleFunctions

/-! The actual cone inclusion, represented as a total-space morphism,
has coordinate sections equal to the actual affine coordinate functions
times the pulled-back line frame. This uses the pinned generic total-space
coordinate theorem, with no MMSetup or bend-and-break endpoint. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

def fullConeTotalMap : Cone.Z (fullJetData X).equations ⟶ Cone.tot (fullConeLine X) (fullJetData X).N :=
  Over.homMk (Cone.inclusion (fullJetData X).equations) rfl

theorem fullCone_entry_frame (U : X.toScheme.affineOpens) {a : Γ(fullConeLine X,U.1)}
    (ha : IsFrame (fullConeLine X) U.1 a) (j : Fin ((fullJetData X).N+1)) :
    ((Scheme.Modules.pullback (Cone.Z (fullJetData X).equations).hom).obj (fullConeLine X)).res le_top
      (Cone.entry (fullConeLine X) (Cone.Z (fullJetData X).equations).hom (fullConeTotalMap X) j) =
      fullConeFrameFunctions X U ha j •
        pullbackSectionsOn (Cone.Z (fullJetData X).equations).hom (fullConeLine X) U.1
          ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) le_rfl a := by
  have hf : pullbackSectionsOn (Cone.Z (fullJetData X).equations).hom (fullConeLine X) U.1
      ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U.1) le_rfl a =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Cone.Z (fullJetData X).equations).hom).unit.app
        (fullConeLine X)).app U.1 a := by
    change ((Scheme.Modules.pullback (Cone.Z (fullJetData X).equations).hom).obj
      (fullConeLine X)).res le_rfl _ = _
    rw [res_self]
    rfl
  rw [fullConeFrameFunctions,fullConeCoordinateFunction_section,hf]
  exact Scheme.totalSpace.totalSpaceHomEquiv_coordinate_res_eq_smul (fullConeLine X)
    ((fullJetData X).N+1) (Cone.Z (fullJetData X).equations) (fullConeTotalMap X) j U.1 ha

end
end RationalCurves.JetAlgebra
