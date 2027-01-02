import RationalCurves.JetAlgebra.ConeSeedScaling
import RationalCurves.JetAlgebra.RadialScalarUnit
import RationalCurves.JetAlgebra.SpecUnitsNaturality
import RationalCurves.ThickenedPoints

/-! The actual universal radial jet, obtained by scaling the actual cone
seed by 1+u_1 t+...+u_b t^b in the truncated ring. No presentation of the
cone is assumed: the homogeneous equations enter through its scaling map. -/

open CategoryTheory AlgebraicGeometry RationalCurves.AffinePoint RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (V : C.toScheme.affineOpens) (k b : ℕ)

def radialJetBase : space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) (k+1)) ⟶ C.toScheme :=
  point V.2 ((constants k).comp MvPolynomial.C)

def radialJetClosedBase : space (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) ⟶ C.toScheme :=
  point V.2 MvPolynomial.C

theorem radialJetBase_center :
    Jets.closed k ≫ radialJetBase C V k b = radialJetClosedBase C V b := by
  rw [Jets.closed, radialJetBase, change_ring]
  apply congrArg (point V.2)
  ext r
  simp only [RingHom.comp_apply, constants, atZero_reduce, Polynomial.coeff_C_zero]

def radialJetUnit : Γ(space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) (k+1)),⊤)ˣ :=
  specUnit (radialScalarUnit Γ(C.toScheme,V.1) k b)

theorem radialJetUnit_center :
    Units.map (Jets.closed (R := MvPolynomial (Fin b) Γ(C.toScheme,V.1)) k).appTop.hom.toMonoidHom
      (radialJetUnit C V k b) = 1 := by
  dsimp only [radialJetUnit, Jets.closed]
  rw [specUnit_naturality, radialScalarUnit_center, specUnit_one]

def fullGeometricRadialJet :
    space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) (k+1)) ⟶ (fullTwistedCone X C f).left :=
  fullScaledSeed X C f (radialJetBase C V k b) (radialJetUnit C V k b)

theorem fullGeometricRadialJet_over :
    fullGeometricRadialJet X C f V k b ≫ (fullTwistedCone X C f).hom = radialJetBase C V k b :=
  fullScaledSeed_over X C f _ _

theorem fullGeometricRadialJet_center :
    Jets.closed k ≫ fullGeometricRadialJet X C f V k b =
      radialJetClosedBase C V b ≫ fullConeSection X C f := by
  dsimp only [fullGeometricRadialJet]
  rw [fullScaledSeed_center X C f _ _ _ (radialJetUnit_center C V k b), radialJetBase_center]

end
end RationalCurves.JetAlgebra
