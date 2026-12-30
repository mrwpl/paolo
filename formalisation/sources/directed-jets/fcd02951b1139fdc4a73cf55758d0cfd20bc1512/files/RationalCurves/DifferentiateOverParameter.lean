import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.Basic

/-! A K-derivation of the function field of the line differentiates
polynomial representatives by the usual chain rule. -/

open Polynomial
namespace RationalCurves.Extension
variable {K : Type*} [Field K]

theorem chain_parameter (D : Derivation K (RatFunc K) (RatFunc K)) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (derivative p) * D RatFunc.X := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, D.map_aeval,
    RatFunc.aeval_X_left_eq_algebraMap, smul_eq_mul]

end RationalCurves.Extension
