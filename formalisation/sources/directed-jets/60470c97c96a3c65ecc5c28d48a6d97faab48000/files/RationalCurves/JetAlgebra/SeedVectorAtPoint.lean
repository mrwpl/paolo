import RationalCurves.JetAlgebra.SeedFrameCoefficients

/-! The actual seed over an affine curve point, expressed as a vector
in the original cone frame. This is an identity of geometric morphisms. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullSeedVector_at_point (α : Γ(C.toScheme,V.1) →+* K) :
    AffinePoint.point V.2 α ≫ (fullSeedToTotal X C f).left =
      (Cone.vector (fullConeLine X) U.2 a (α.comp (f.appLE U.1 V.1 hf).hom)
        (α ∘ fullCurveSeedValues X C f U V hf ha)).left := by
  apply Cone.vector_pull (fullConeLine X) U.2 a _ _ (AffinePoint.point V.2 α)
    (AffinePoint.along V.2 f U.2 hf α) (fullSeedToTotal X C f) hf
    (AffinePoint.lands V.2 α) (fullCurveSeedValues X C f U V hf ha)
  · intro j
    rw [fullSeedToTotal_entry]
    exact fullSeedCoordinate_frame X C f U V hf ha j
  · intro j
    exact (Cone.toGlobal_point V.2 α _).symm

end
end RationalCurves.JetAlgebra
