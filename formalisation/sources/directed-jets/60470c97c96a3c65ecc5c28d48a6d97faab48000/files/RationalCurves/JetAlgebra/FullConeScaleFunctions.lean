import RationalCurves.JetAlgebra.ConeScaleFunctions
import RationalCurves.JetAlgebra.ConeCoefficientSections

/-! Scalar multiplication of the actual chosen-cone coordinate functions. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

abbrev fullConeScale {W : Scheme.{u}} (v : Γ(W,⊤)ˣ)
    (g : W ⟶ (Cone.Z (fullJetData X).equations).left) :=
  twistedAffineCone.scale (fullConeLine X) (fullJetData X).N
    (fullJetData X).equations.deg (fullJetData X).equations.F (fullJetData X).equations.homogeneous v g

theorem fullConeScale_lands {W : Scheme.{u}} (v : Γ(W,⊤)ˣ)
    (g : W ⟶ (Cone.Z (fullJetData X).equations).left)
    (U : X.toScheme.Opens) (B : W.Opens)
    (hB : B ≤ g ⁻¹ᵁ ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U)) :
    B ≤ fullConeScale X v g ⁻¹ᵁ ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U) :=
  cone_scale_lands (fullConeLine X) (fullJetData X).N (fullJetData X).equations.deg
    (fullJetData X).equations.F (fullJetData X).equations.homogeneous v g U B hB

theorem fullConeCoordinateFunction_scale {W : Scheme.{u}} (v : Γ(W,⊤)ˣ)
    (g : W ⟶ (Cone.Z (fullJetData X).equations).left)
    (U : X.toScheme.Opens) (B : W.Opens)
    (hB : B ≤ g ⁻¹ᵁ ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U))
    (j : Fin ((fullJetData X).N+1)) (α : Γ(dual (fullConeLine X),U)) :
    ((fullConeScale X v g).appLE ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U) B
        (fullConeScale_lands X v g U B hB)).hom ((fullConeCoordinateFunction X j).app U α) =
      (W.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom (v : Γ(W,⊤)) *
        (g.appLE ((Cone.Z (fullJetData X).equations).hom ⁻¹ᵁ U) B hB).hom
          ((fullConeCoordinateFunction X j).app U α) := by
  let ξ : Γ(dual (Scheme.Modules.pow (fullConeLine X) ((fullJetData X).N+1)),U) :=
    ((dualMap (biproduct.π (fun _ : Fin ((fullJetData X).N+1) => fullConeLine X) j)).val.app
      (Opposite.op U)).hom α
  have hc : (fullConeCoordinateFunction X j).app U α =
      coneLinearFunction (fullConeLine X) (fullJetData X).N (fullJetData X).equations.deg
        (fullJetData X).equations.F (fullJetData X).equations.homogeneous U ξ :=
    fullConeCoordinateFunction_section X j U α
  simp only [hc]
  exact cone_scale_linearFunction (fullConeLine X) (fullJetData X).N
    (fullJetData X).equations.deg (fullJetData X).equations.F (fullJetData X).equations.homogeneous
    v g U B hB ξ

end
end RationalCurves.JetAlgebra
