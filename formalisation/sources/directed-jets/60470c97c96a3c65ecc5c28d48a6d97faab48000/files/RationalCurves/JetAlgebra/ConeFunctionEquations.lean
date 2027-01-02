import RationalCurves.JetAlgebra.ConeFrameEntries

/-! The actual affine coordinate functions on the actual chosen cone
satisfy every defining equation. The canonical ring-valued point and
the proved coordinate/frame identity compare its actual inclusion with
the tuple construction; the zero-scheme equation criterion then applies. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)

theorem fullConeFrameFunctions_equations (U : X.toScheme.affineOpens)
    {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (j : (fullJetData X).equations.ι) :
    let π := (Cone.Z (fullJetData X).equations).hom
    MvPolynomial.eval₂Hom ((π.appLE U.1 (π ⁻¹ᵁ U.1) le_rfl).hom.comp (Cone.fieldOn K U.1))
      (fullConeFrameFunctions X U ha) ((fullJetData X).equations.F j) = 0 := by
  let π := (Cone.Z (fullJetData X).equations).hom
  let W := π ⁻¹ᵁ U.1
  let R := Γ((Cone.Z (fullJetData X).equations).left,W)
  letI : IsAffineHom π := twistedAffineCone_isAffineHom (fullConeLine X) (fullJetData X).N
    (fullJetData X).equations.deg (fullJetData X).equations.F (fullJetData X).equations.homogeneous
  let hW : IsAffineOpen W := U.2.preimage π
  let φ := AffinePoint.point hW (RingHom.id R)
  let α : Γ(X.toScheme,U.1) →+* R := (π.appLE U.1 W le_rfl).hom
  let w := fullConeFrameFunctions X U ha
  have hπ : φ ≫ π = AffinePoint.point U.2 α := by
    exact (AffinePoint.along hW π U.2 le_rfl (RingHom.id R)).trans
      (congrArg (AffinePoint.point U.2) (RingHom.id_comp α))
  have hm : φ ≫ (fullConeTotalMap X).left = (Cone.vector (fullConeLine X) U.2 a α w).left :=
    Cone.vector_pull (fullConeLine X) U.2 a α w φ hπ (fullConeTotalMap X) le_rfl
      (AffinePoint.lands hW (RingHom.id R)) w (fun i => fullCone_entry_frame X U ha i)
      (fun i => (Cone.toGlobal_point hW (RingHom.id R) (w i)).symm)
  have hI : Cone.ideal (fullJetData X).equations ≤ (Cone.vector (fullConeLine X) U.2 a α w).left.ker :=
    (Cone.cone_points (fullJetData X).equations _).mpr ⟨φ,hm⟩
  exact ((Cone.equations (fullJetData X).equations U.2 a α w ha).mp hI) j

end
end RationalCurves.JetAlgebra
