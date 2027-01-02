import RationalCurves.JetAlgebra.GlobalRadialAction

/-! The actual unit of the global jet algebra reads as the coefficient
ring unit under the canonical based-jet chart. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)

theorem fullJetSection_unit (c : Γ(C.toScheme,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V 0 ((fullJetAlgebra X C f k).one.app V.1 c) =
      algebraMap Γ(C.toScheme,V.1) (BasedJetAlgebra
        (relativeJetScheme.augmentation (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) V.1) k) c := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let α := jetRescalingAction (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k
  let χ := relativeJetScheme.chartEquiv (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k (Scheme.affineSite V)
  have h₁ := GroupSchemeAction.weightPartιApp_one_app α V.1 c
  have h₂ : χ.symm (((relativeJetScheme (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k).hom.app V.1).hom c) =
      algebraMap Γ(C.toScheme,V.1) (BasedJetAlgebra
        (relativeJetScheme.augmentation (fullTwistedCone X C f) (fullConeSection X C f)
          (fullConeSection_over X C f) V.1) k) c :=
    χ.injective ((RingEquiv.apply_symm_apply _ _).trans
      (relativeJetScheme.chartEquiv_unitHom (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k (Scheme.affineSite V) c).symm)
  exact (congrArg χ.symm h₁).trans h₂

theorem fullJetSection_one :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V 0
      ((fullJetAlgebra X C f k).one.app V.1 (1 : Γ(C.toScheme,V.1))) = 1 :=
  (fullJetSection_unit X C f k V 1).trans (map_one _)

end
end RationalCurves.JetAlgebra
