import RationalCurves.PolynomialAtCentre

/-! Exact polynomial realizations with original centre and a nonconstant ratio. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Jets Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600


variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}


variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

variable [IsAlgClosed K] [C.Over (Spec (CommRingCat.of K))]
    [LocallyOfFiniteType (overField K C)]

variable {Z : Scheme.{u}} (j : Z ⟶ P.total) (z : Z) (hz : (j ≫ P.π) z ∈ P.site.toOpens)
    (b : ℕ) (cut : Block.Cut (j ≫ P.ι) b) (hb : 0 < b) (hk : k = d.system.δ * b)
    (q : Fin k) (I J : Fin (Block.size q) → Fin (d.N+1))

include cut hb hk in
theorem polynomial_at_centre_expanded (hf : f ≫ overField K X = overField K C)
    (hc : IsClosed ({(j ≫ P.π) z} : Set C))
    (hm : P.test q I J ∉ (P.atPoint j z hz).asHomogeneousIdeal) :
    ∃ α : Γ(X,P.param.patch.c.base) →+* K,
      α.comp (fieldOn K P.param.patch.c.base) = RingHom.id K ∧
      (∀ t, AffinePoint.point P.param.patch.c.baseAffine α t = f ((j ≫ P.π) z)) ∧
      ∃ Q : Fin (d.N+1) → Polynomial K,
        (∀ i, (Q i).coeff 0 = α (P.param.patch.seedValues i)) ∧
        α (P.param.patch.seedValues P.param.patch.l) ≠ 0 ∧
        (∀ i, (Q i).natDegree ≤ b) ∧
        (∀ a, MvPolynomial.eval₂Hom Polynomial.C Q (d.equations.F a) = 0) ∧
        (∀ t, (∑ i, MvPolynomial.eval₂Hom Polynomial.C Q
          ((d.system.polynomial t).coeff i) * Polynomial.derivative (Q i)) = 0) ∧
        ∃ i, Polynomial.C (α (P.param.patch.seedValues P.param.patch.l)) * Q i ≠
            Polynomial.C (α (P.param.patch.seedValues i)) * Q P.param.patch.l :=
  P.at_centre j z hz b cut hb hk q I J hf hc hm

#check polynomial_at_centre_expanded
#check Plot.solution
#print axioms Jets.Family.test.based
#print axioms Jets.Family.test.coefficient
#print axioms Jets.Family.test.directed
#print axioms Jets.Based.varies
#print axioms Cone.Data.Chart.Solution
#print axioms Cone.Data.Plot.readBase
#print axioms Cone.Data.Plot.solution
#print axioms Cone.Data.Plot.at_centre
#print axioms polynomial_at_centre_expanded
end
end RationalCurves
