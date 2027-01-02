import RationalCurves.JetAlgebra.HomogeneousIdealCoefficients
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.FiberPolynomialExtensionDegreeFiberSectionsPolynomialFrameCoordinateMonomialFrameCoefficient
import MiyaokaMori.AlgebraicGeometry.Modules.NonvanishingLocusTensorSection

/-! Actual frames for the native monoidal radial source and the section
criterion for a morphism to vanish on a framed open. -/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem frame_tensorSections {Y : Scheme.{u}} {A B : Y.Modules} [A.IsLineBundle] [B.IsLineBundle]
    {U : Y.Opens} {a : Γ(A,U)} {b : Γ(B,U)} (ha : IsFrame A U a) (hb : IsFrame B U b) :
    IsFrame (A ⊗ B) U (tensorSections A B U a b) := by
  have h := frame_map_iso (tensorIsoTensorObj A B) (ha.moduleTensorSection hb)
  rw [tensorIsoTensorObj_hom_app_moduleTensorSection] at h
  exact h

theorem frame_hom_app_zero {Y : Scheme.{u}} {M N : Y.Modules} {U : Y.Opens} {e : Γ(M,U)}
    (he : IsFrame M U e) (φ : M ⟶ N) (hφ : φ.app U e = 0)
    (W : Y.Opens) (hW : W ≤ U) (x : Γ(M,W)) : φ.app W x = 0 := by
  rw [← he.coord_smul_frame hW x,Hom.app_smul]
  have hn := app_res' φ hW e
  change φ.app W (M.res hW e) = N.res hW (φ.app U e) at hn
  rw [hn,hφ]
  exact (congrArg (fun z : Γ(N,W) => he.coord hW x • z) (map_zero _)).trans (smul_zero _)

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullRadialSourceFrame_isFrame :
    IsFrame (dual (fullCurveLine X C f) ⊗ dual (fullCurveLine X C f)) V.1
      (tensorSections (dual (fullCurveLine X C f)) (dual (fullCurveLine X C f)) V.1
        (fullCurveDualFrame X C f U V hf ha) (fullCurveDualFrame X C f U V hf ha)) :=
  frame_tensorSections (fullCurveDualFrame_isFrame X C f U V hf ha)
    (fullCurveDualFrame_isFrame X C f U V hf ha)

end
end RationalCurves.JetAlgebra
