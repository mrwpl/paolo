import RationalCurves.TwistDegree

/-! Expanded comparison on the curve, using the degree predicate
without selecting a function assigning degrees. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection AlgebraicGeometry.Divisors
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

theorem twist_degree_expanded {K : Type u} [Field K] (C : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral C.scheme] [IsNoetherian C.scheme] [IsProper C.toBase]
    (hC : topologicalKrullDim C.scheme ≤ 1)
    {M : C.scheme.Modules} {r : ℕ} (L : C.scheme.Modules) [L.IsLineBundle]
    (hr : ∀ x : C.scheme, ∃ U : C.scheme.Opens, x ∈ U ∧ Nonempty (BundleFrame M U (Fin r)))
    (e a : ℤ) (he : HasCurveModuleDegree C (moduleExteriorPower C.scheme M r) e)
    (ha : HasCurveModuleDegree C L a) :
    Nonempty (moduleExteriorPower C.scheme (Scheme.Modules.tensor M L) r ≅
      Scheme.Modules.tensor (moduleExteriorPower C.scheme M r) (moduleTensorPower L r)) ∧
    HasCurveModuleDegree C (moduleExteriorPower C.scheme (Scheme.Modules.tensor M L) r)
      (e + (r : ℤ) * a) := by
  letI := Twist.line (M := M) (r := r) hr
  letI := Twist.line (Twist.rank (M := M) (r := r) (L := L) hr)
  refine ⟨⟨Twist.determinant L hr⟩,?_⟩
  rw [curveModuleDegree_value_unique C _ he (CurveDegree.spec C hC _),
    curveModuleDegree_value_unique C _ ha (CurveDegree.spec C hC _),
    ← Twist.degree C hC L hr]
  exact CurveDegree.spec C hC _

#check Twist.determinant
#check Twist.degree
#check twist_degree_expanded
#print axioms twist_degree_expanded
#print axioms Twist.raw
#print axioms Twist.raw_pure
#print axioms Twist.raw_res
#print axioms Twist.localTensor
#print axioms Twist.remove
#print axioms Twist.remove_pure
#print axioms Twist.basis
#print axioms Twist.basis_apply
#print axioms Twist.frame
#print axioms Twist.chart
#print axioms Twist.subchart
#print axioms Twist.common
#print axioms Twist.rank
#print axioms Twist.scalar
#print axioms Twist.matrix
#print axioms Twist.det_change
#print axioms Twist.tensor_change
#print axioms Twist.compare
#print axioms Twist.independent
#print axioms Twist.comparison
#print axioms Twist.determinant
#print axioms Twist.line
#print axioms Twist.degree
end
end RationalCurves
