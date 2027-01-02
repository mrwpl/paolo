import RationalCurves.JetAlgebra.RadialSourceFrames

/-! Multiplication and weight-index transport under the actual canonical
jet-section reader. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)

theorem fullJetSection_sectionsGMul (m n : ℕ)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1)) (y : Γ((fullJetAlgebra X C f k).part n,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (m+n) ((fullJetAlgebra X C f k).sectionsGMul V.1 x y) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x *
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V n y := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let α := jetRescalingAction (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k
  let χ := relativeJetScheme.chartEquiv (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k (Scheme.affineSite V)
  change χ.symm (GroupSchemeAction.weightPartιApp α (m+n) V.1
    ((fullJetAlgebra X C f k).sectionsGMul V.1 x y)) = _
  exact (congrArg χ.symm (GroupSchemeAction.weightPartιApp_sectionsGMul α m n V.1 x y)).trans
    (map_mul χ.symm _ _)

theorem fullJetSection_mul (m n : ℕ)
    (x : Γ((fullJetAlgebra X C f k).part m,V.1)) (y : Γ((fullJetAlgebra X C f k).part n,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (m+n)
      (((fullJetAlgebra X C f k).mul m n).app V.1
        (tensorSections ((fullJetAlgebra X C f k).part m) ((fullJetAlgebra X C f k).part n) V.1 x y)) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x *
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V n y :=
  fullJetSection_sectionsGMul X C f k V m n x y

theorem fullJetSection_cast (m n : ℕ) (h : m = n) (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V n
      ((eqToHom (congrArg (fullJetAlgebra X C f k).part h)).app V.1 x) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x := by
  cases h
  rfl

end
end RationalCurves.JetAlgebra
