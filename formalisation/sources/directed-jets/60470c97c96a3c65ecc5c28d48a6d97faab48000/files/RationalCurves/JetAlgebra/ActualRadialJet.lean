import RationalCurves.JetAlgebra.GeometricRadialJet
import RationalCurves.JetAlgebra.BasedJetFromGeometry

/-! The actual radial homomorphism out of the actual based-jet algebra.
It is represented by the geometric radial jet, not assumed as extra data.
The explicit formula on coordinate generators is a further comparison. -/

open CategoryTheory AlgebraicGeometry RationalCurves.AffinePoint RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (V : C.toScheme.affineOpens) (k b : ℕ)

def fullRadialPoint :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    MiyaokaMori.BasedAffineJet.Point
      (relativeJetScheme.augmentation (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) V.1) (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) k :=
  basedJetFromGeometry (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) V k (fullGeometricRadialJet X C f V k b)
    (fullGeometricRadialJet_over X C f V k b) (fullGeometricRadialJet_center X C f V k b)

def fullRadialJetEval :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k →ₐ[Γ(C.toScheme,V.1)]
      MvPolynomial (Fin b) Γ(C.toScheme,V.1) :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  (BasedJetAlgebra.homEquiv _ k).symm (fullRadialPoint X C f V k b)

theorem fullRadialJetEval_point :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    BasedJetAlgebra.homEquiv _ k (fullRadialJetEval X C f V k b) = fullRadialPoint X C f V k b :=
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  (BasedJetAlgebra.homEquiv _ k).apply_symm_apply _

theorem fullRadialJetEval_coeffClass (n : ℕ) (hn : n ≤ k)
    (a : Γ((fullTwistedCone X C f).left, (fullTwistedCone X C f).hom ⁻¹ᵁ V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullRadialJetEval X C f V k b
      (BasedJetAlgebra.coeffClass (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k n a) =
      MiyaokaMori.Jet.TruncatedJetRing.coeff k n hn
        (basedJetGeometryRead (fullTwistedCone X C f) V k (fullGeometricRadialJet X C f V k b)
          (fullGeometricRadialJet_over X C f V k b) a) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  exact BasedJetAlgebra.lift_coeffClass _ k _ _
    (BasedJetAlgebra.homEquiv_invFun_smul _ k (fullRadialPoint X C f V k b))
    (BasedJetAlgebra.homEquiv_invFun_epsilon _ k (fullRadialPoint X C f V k b)) n hn a

end
end RationalCurves.JetAlgebra
