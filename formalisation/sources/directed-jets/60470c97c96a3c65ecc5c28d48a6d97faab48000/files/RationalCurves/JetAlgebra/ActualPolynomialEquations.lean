import RationalCurves.JetAlgebra.CurveFunctionEquations
import RationalCurves.JetAlgebra.CharacterEquations
import RationalCurves.JetAlgebra.ActualCharacterPolynomial
import RationalCurves.PolynomialRealisation

/-! The actual character polynomials satisfy the actual chosen cone
equations as identities. Universal-jet congruences, the high-ideal cutoff
and k=delta*b are used in precisely that order. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  [f.IsOver (Spec (CommRingCat.of K))]
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)

theorem fullCharacterPolynomial_congruence (k : ℕ)
    (β : fullAffineJetRing X C f V k →+* K)
    (hβ : β.comp (fullAffineJetFieldMap X C f V k) = RingHom.id K)
    (j : (fullJetData X).equations.ι) :
    Jets.reduce (k+1) (MvPolynomial.eval₂Hom Polynomial.C
      (fullCharacterPolynomial X C f U V hf ha k β) ((fullJetData X).equations.F j)) = 0 := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  exact characterPolynomial_equation
    (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1)
    k β (Cone.fieldOn K V.1) hβ (fullCurveFrameFunctions X C f U V hf ha)
    ((fullJetData X).equations.F j)
    (by
      change MvPolynomial.eval₂Hom
        (((fullTwistedCone X C f).hom.app V.1).hom.comp (Cone.fieldOn K V.1))
        (fullCurveFrameFunctions X C f U V hf ha) ((fullJetData X).equations.F j) = 0
      simpa only [Scheme.Hom.appLE_eq_app] using
        fullCurveFrameFunctions_equations X C f U V hf ha j)

theorem fullCharacterPolynomial_identities (b : ℕ)
    (β : fullAffineJetRing X C f V ((fullJetData X).system.δ*b) →+* K)
    (hβ : β.comp (fullAffineJetFieldMap X C f V ((fullJetData X).system.δ*b)) = RingHom.id K)
    (hI : fullAffineHighIdeal X C f U V hf ha ((fullJetData X).system.δ*b) b ≤ RingHom.ker β)
    (j : (fullJetData X).equations.ι) :
    MvPolynomial.eval₂Hom Polynomial.C
      (fullCharacterPolynomial X C f U V hf ha ((fullJetData X).system.δ*b) β)
      ((fullJetData X).equations.F j) = 0 := by
  apply Jets.zero_of_low_degree
    (fullCharacterPolynomial_congruence X C f U V hf ha _ β hβ j)
  apply Nat.lt_succ_of_le
  exact Jets.substituted_degree
    (fullCharacterPolynomial_cutoff X C f U V hf ha _ β b hI)
    (((fullJetData X).equations.homogeneous j).totalDegree_le.trans
      ((fullJetData X).equations.deg_le j))

end
end RationalCurves.JetAlgebra
