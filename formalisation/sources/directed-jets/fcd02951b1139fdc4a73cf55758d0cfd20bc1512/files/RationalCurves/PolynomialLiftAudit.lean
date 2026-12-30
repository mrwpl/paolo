import RationalCurves.PolynomialChartLift

/-! Literal localization and chart entries for the lift through the seed. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone AffinePoint Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}


variable (A : d.Chart n r)
    (α : Γ(X,A.c.base) →+* K)
    (Q : Fin (d.N+1) → Polynomial K)
variable {b : ℕ} (hα : α.comp (fieldOn K A.c.base) = RingHom.id K)
    (hQ : A.Solution α b Q)

include hα hQ in
theorem polynomial_lift_expanded :
    ∃ p : Polynomial K, p ≠ 0 ∧
      ∃ o : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Localization.Away p)), o ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away p))) =
        Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := K))) ∧
      ∃ β : Γ(punctured d.equations,A.c.domain) →+* Localization.Away p,
        point A.c.affine β ≫ π₁ d.equations = point A.c.baseAffine (((algebraMap (Polynomial K) (Localization.Away p)).comp Polynomial.C).comp α) ∧
        o ≫ point A.c.affine β = point A.c.baseAffine α ≫ seed d.equations ∧
        β ∘ A.w = algebraMap (Polynomial K) (Localization.Away p) ∘ Q :=
  A.polynomial_lift α Q hα hQ

#check polynomial_lift_expanded
#check Cone.Data.Chart.cone_map
#check Extension.near_zero
#print axioms Extension.origin
#print axioms Extension.near_zero
#print axioms Cone.Data.Chart.neighbourhood
#print axioms Cone.Data.Chart.cone_map
#print axioms Cone.Data.Chart.polynomial_lift
#print axioms polynomial_lift_expanded
end
end RationalCurves
