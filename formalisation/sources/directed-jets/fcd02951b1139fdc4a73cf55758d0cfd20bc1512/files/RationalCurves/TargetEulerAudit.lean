import RationalCurves.EvaluateOnTarget

/-! Expand the entire finite polynomial test on the target chart. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}



theorem test_downstairs_expanded (A : d.Chart n r) {R : Type*} [CommRing R]
    (g : Γ(X,A.target) →+* R) (z : Γ(Omega (overField K X),A.target) →ₛₗ[g] R)
    (h : ∀ u, (∑ j, MvPolynomial.eval₂Hom (g.comp (fieldOn K A.target))
        (fun b => g ((d.e.emb.app A.ambient).hom (restriction A.standard (ratio K A.l b))))
        ((d.system.polynomial u).coeff j) *
        z (Tangent.d (overField K X) ((d.e.emb.app A.ambient).hom
          (restriction A.standard (ratio K A.l j))))) = 0) :
    ∀ x, (Pfaffian.transpose i).app A.target x = 0 → z x = 0 :=
  A.euler_suffices g z h

#check test_downstairs_expanded
#check Projective.descend_expression
#print axioms Projective.BoundedSystem.test_target
#print axioms Projective.descend
#print axioms Projective.descend_diff
#print axioms Projective.descend_expression
#print axioms Cone.Data.Chart.coefficients
#print axioms Cone.Data.Chart.euler_suffices
#print axioms test_downstairs_expanded
end
end RationalCurves
