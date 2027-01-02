import RationalCurves.UniformCurveTest

/-! Check the strict inequality with both pullbacks, integer powers
and the factorial polarization made explicit. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
open Cone Cone.Data
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Cone.Data i} {f : C ⟶ X}
  {n r k : ℕ} (P : d.Plot f n r k) [IsIntegral C] [NeZero k]
  (B : C.Modules) [B.IsLineBundle]

theorem uniform_test_expanded (hB : IsAmple B)
    (a : ℤ) (b q z : ℕ) (ha : 0 ≤ a) (hb : 0 < b) (hq : 0 < q)
    (t : ℚ) (ht : (a : ℚ) / b < t) (e : ((q*k.factorial : ℕ) : ℚ)*t = z) :
    let U := (Scheme.Modules.pullback P.ι).obj
      (Ambient.twist (d.curveLine f) k (d.N+1) k.factorial)
    let F := (Scheme.Modules.pullback P.π).obj B
    ∃ w m : ℕ, 0 < m ∧ IsAmple (Scheme.Modules.tensor U (tensorPow F w)) ∧
    ∀ (R : AlgebraicGeometry.Proj.SchemeOver K) [IsIntegral R.scheme]
      [IsNoetherian R.scheme] [IsProper R.toBase] (hR : topologicalKrullDim R.scheme ≤ 1)
      (j : R.scheme ⟶ P.total) [IsClosedImmersion j],
      m * CurveDegree.deg R hR ((Scheme.Modules.pullback j).obj
        (Scheme.Modules.tensor (tensorPow U q) (tensorPow F z))) <
        CurveDegree.deg R hR ((Scheme.Modules.pullback j).obj
          (Scheme.Modules.tensor U (tensorPow F w))) →
    let x := CurveDegree.deg R hR ((Scheme.Modules.pullback j).obj U)
    let y := CurveDegree.deg R hR ((Scheme.Modules.pullback (j ≫ P.π)).obj B)
    (b : ℤ)*x + k.factorial*a*y < 0 ∧ 0 < y ∧ x < 0 :=
  P.uniform_test B hB a b q z ha hb hq t ht e

#check Cone.Data.Plot.uniform_test
#check uniform_test_expanded
#print axioms uniform_test_expanded
#print axioms Cone.Data.Plot.largeTwist
#print axioms Cone.Data.Plot.restrictTwistIso
#print axioms Cone.Data.Plot.eventually_ample
#print axioms Positivity.gap
#print axioms Positivity.large
#print axioms Positivity.lower_slope
#print axioms CurveDegree.pow
#print axioms CurveDegree.ample
#print axioms CurveDegree.along
#print axioms CurveDegree.along_tensor
#print axioms CurveDegree.along_pow
#print axioms CurveDegree.along_ample
#print axioms CurveDegree.along_comp
#print axioms Cone.Data.Plot.uniform_test

end
end RationalCurves
