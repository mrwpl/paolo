import RationalCurves.JetAlgebra.CurveFunctionGenerators

/-! A surjective polynomial coordinate map for the actual based-jet
algebra of the pulled-back cone. The variables are the actual chosen
global coefficient maps, read in the canonical affine jet chart. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hV : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCurveFrameFunctions_adjoin_relative :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    Algebra.adjoin Γ(C.toScheme,V.1) (Set.range (fullCurveFrameFunctions X C f U V hV ha)) = ⊤ := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  have h := fullCurveFrameFunctions_adjoin X C f U V hV ha
  have e : ((fullTwistedCone X C f).hom.appLE V.1
      ((fullTwistedCone X C f).hom ⁻¹ᵁ V.1) le_rfl).hom.toAlgebra =
      relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1 := by
    exact congrArg (fun ψ : Γ(C.toScheme,V.1) →+*
      Γ((fullTwistedCone X C f).left, (fullTwistedCone X C f).hom ⁻¹ᵁ V.1) => ψ.toAlgebra)
      (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app (fullTwistedCone X C f).hom (U := V.1)))
  exact e ▸ h

def fullBasedJetCoordinateEval :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    MvPolynomial (Fin k × Fin ((fullJetData X).N+1)) Γ(C.toScheme,V.1) →ₐ[Γ(C.toScheme,V.1)]
      BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  MvPolynomial.aeval (R := Γ(C.toScheme,V.1))
    (coefficientGenerators (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k (fullCurveFrameFunctions X C f U V hV ha))

theorem fullBasedJetCoordinateEval_surjective :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    Function.Surjective (fullBasedJetCoordinateEval X C f k U V hV ha) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  exact coefficient_eval_surjective _ k _ (fullCurveFrameFunctions_adjoin_relative X C f U V hV ha)

theorem fullBasedJetCoordinateEval_X (q : Fin k) (j : Fin ((fullJetData X).N+1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullBasedJetCoordinateEval X C f k U V hV ha (MvPolynomial.X (q,j)) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V (q.val+1)
        ((fullCoefficientMap X C f k q j).app V.1
          ((fullCurveDualPullback X C f).inv.app V.1
            (pullbackSectionsOn f (dual (fullConeLine X)) U.1 V.1 hV ha.dualSec))) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  dsimp only [fullBasedJetCoordinateEval]
  rw [MvPolynomial.aeval_X, coefficientGenerators, fullCoefficientMap_chart]
  rfl

end
end RationalCurves.JetAlgebra
