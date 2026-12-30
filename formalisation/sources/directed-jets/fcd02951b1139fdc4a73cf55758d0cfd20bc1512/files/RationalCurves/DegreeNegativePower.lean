import RationalCurves.LineInjectionDegree
import RationalCurves.PullNegative

/-! A comparison with the pullback of a negative power bounds
the degree by the negative exponent times the pullback degree. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection AlgebraicGeometry.Divisors
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {K : Type u} [Field K] (C : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral C.scheme] [IsNoetherian C.scheme] [IsProper C.toBase]
  (hC : topologicalKrullDim C.scheme ≤ 1)
  (M N : C.scheme.Modules) [M.IsLineBundle] [N.IsLineBundle]

theorem pulled {X : Scheme.{u}} (f : C.scheme ⟶ X)
    (L : X.Modules) [L.IsLineBundle] (c : ℕ)
    (t : M ⟶ (Scheme.Modules.pullback f).obj (moduleNegativePower L c)) [Mono t] :
    deg C hC M ≤ -((deg C hC ((Scheme.Modules.pullback f).obj L)) * (c : ℤ)) := by
  refine (monotone C hC M _ t).trans (le_of_eq ?_)
  rw [congr C hC _ _ (Wedge.negative f (Iso.refl ((Scheme.Modules.pullback f).obj L)) c),
    negative,neg_mul,mul_comm]

end
end RationalCurves.CurveDegree
