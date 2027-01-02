import RationalCurves.PointGeneration
import RationalCurves.LineInjectionDegree

/-! The lower bound furnished by global generation at a single
point of an integral proper curve. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection AlgebraicGeometry.Divisors
open RationalCurves.CurveDegree
universe u
namespace RationalCurves.SpansAt
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3800

variable {K : Type u} [Field K] (C : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral C.scheme] [IsNoetherian C.scheme] [IsProper C.toBase]
  (hC : topologicalKrullDim C.scheme ≤ 1)
  {M : C.scheme.Modules} {x : C.scheme} {r : ℕ}

include hC in
theorem det_nonnegative (hr : BundleRank M r) (g : SpansAt M x) :
    letI := Twist.line hr
    0 ≤ deg C hC (moduleExteriorPower C.scheme M r) := by
  letI := Twist.line hr
  obtain ⟨s,hs⟩ := g.det hr
  exact CurveDegree.nonnegative C hC _ s hs

include hC in
theorem twist_nonnegative (L : C.scheme.Modules) [L.IsLineBundle]
    (hL : HasCurveModuleDegree C L 1) (hr : BundleRank M r) (a : ℕ)
    (g : SpansAt (moduleTensor M (moduleTensorPower L a)) x) :
    letI := Twist.line hr
    0 ≤ deg C hC (moduleExteriorPower C.scheme M r) + (a : ℤ) * (r : ℤ) := by
  letI := Twist.line hr
  have h := det_nonnegative C hC (Twist.rank hr) g
  have e := curveModuleDegree_value_unique C _ (spec C hC L) hL
  rw [Twist.degree C hC _ hr,CurveDegree.power,e,mul_one,mul_comm (r : ℤ)] at h
  exact h

end
end RationalCurves.SpansAt
