import RationalCurves.ScalarPolynomial

/-! Degree, nonzero minor, general point, and the two exact equations. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data AlgebraicGeometry.Intersection CategoryTheory.Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [Smooth (Cone.overField K X)] [IsIntegral X]
  {V : X.Modules} {i : V ⟶ Tangent.fields (Cone.overField K X)}
  [V.IsCoherent] [Mono i] (d : Cone.Data i) (C : SmoothProjectiveCurve K)
  (f : C.carrier ⟶ X) (n : ℕ) [SmoothOfRelativeDimension n (Cone.overField K X)]
  (hc : CharZero K ∨ IsIso i) (hs : (cokernel i).IsTorsionFree)
  (c : C.carrier) (hclosed : IsClosed ({c} : Set C.carrier)) (hx : f c ∈ Pfaffian.regular i)
  (D : ℤ)
  (hD : HasCurveModuleDegree (⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩ :
    AlgebraicGeometry.Proj.SchemeOver K)
    ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (f c)))) D)
  (hd : 0 < D)

include hc hs hclosed hx hD hd in
theorem polynomial_from_scalars_expanded (hX : IsProjectiveOver K X)
    (hf : f ≫ overField K X = overField K C.carrier)
    (hn : ∃ a b, f a ≠ f b) :
    ∃ (b : ℕ) (A : d.Chart n (rankAtStalk V (f c))) (W : X.Opens),
      (∃ a, f a ∈ W) ∧
      ∀ x ∈ W, x ∈ Set.range f → IsClosed ({x} : Set X) → ∃ α : Γ(X,A.c.base) →+* K,
        α.comp (fieldOn K A.c.base) = RingHom.id K ∧
        (∀ t, AffinePoint.point A.c.baseAffine α t = x) ∧
        ∃ Q : Fin (d.N+1) → Polynomial K,
          (∀ i, (Q i).coeff 0 = α (A.seedValues i)) ∧ α (A.seedValues A.l) ≠ 0 ∧
          (∀ i, (Q i).natDegree ≤ b) ∧
          (∀ a, MvPolynomial.eval₂Hom Polynomial.C Q (d.equations.F a) = 0) ∧
          (∀ t, (∑ i, MvPolynomial.eval₂Hom Polynomial.C Q
            ((d.system.polynomial t).coeff i) * Polynomial.derivative (Q i)) = 0) ∧
          ∃ i, Polynomial.C (α (A.seedValues A.l)) * Q i ≠
              Polynomial.C (α (A.seedValues i)) * Q A.l :=
  d.polynomial_from_scalars C f n hc hs c hclosed hx D hD hd hX hf hn

#check polynomial_from_scalars_expanded
#check Cone.Data.Plot.not_ample_from_scalars
#check Cone.Data.negative_from_scalars
#print axioms Cone.Data.Plot.not_ample_from_scalars
#print axioms Cone.Data.negative_from_scalars
#print axioms Cone.Data.polynomial_from_scalars
#print axioms polynomial_from_scalars_expanded
end
end RationalCurves
