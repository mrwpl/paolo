import RationalCurves.JetAlgebra.CoherentGenerators
import RationalCurves.JetAlgebra.CurveDegrees
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.LineBundleOfModules

/-! The generator degree bound in the precise negative twists used by the
manuscript's double filtration. The line degree is compared through the
proved rational-section degree specification, not through a fallback.
The actual global maps onto Gp,i still have to be constructed separately.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

local instance : IsProper (curveBase C).toBase := C.isProper
local instance : IsNoetherian C.toScheme := properFieldScheme_isNoetherian (curveBase C).toBase

def negativeLine (A : LineBundle C.toVariety) (n : ℕ) : LineBundle C.toVariety :=
  LineBundle.ofModules (moduleNegativePower A.toModules n)

theorem negativeLine_degree (A : LineBundle C.toVariety) (n : ℕ) :
    (negativeLine C A n).degree = -(n : ℤ) * A.degree := by
  calc
    _ = CurveDegree.deg (curveBase C) (le_of_eq C.dim_one) (moduleNegativePower A.toModules n) :=
      LineBundle.degree_eq_of_hasCurveModuleDegree (negativeLine C A n)
        (CurveDegree.spec (curveBase C) (le_of_eq C.dim_one) (moduleNegativePower A.toModules n))
    _ = -(n : ℤ) * CurveDegree.deg (curveBase C) (le_of_eq C.dim_one) A.toModules :=
      CurveDegree.negative (curveBase C) (le_of_eq C.dim_one) A.toModules n
    _ = _ := by
      rw [← LineBundle.degree_eq_of_hasCurveModuleDegree A
        (CurveDegree.spec (curveBase C) (le_of_eq C.dim_one) A.toModules)]

theorem coherent_generated_negative_degree (A : LineBundle C.toVariety)
    (G : C.toScheme.Modules) [G.IsCoherent] (n : ℕ) {t : ℕ}
    (φ : Fin t → (moduleNegativePower A.toModules n ⟶ G))
    (hφ : Epi (biproduct.desc φ)) :
    -A.degree * (n : ℤ) * (coherentRank G : ℤ) ≤ coherentDegree C G := by
  have h := coherent_generated_line_degree C (negativeLine C A n) G φ hφ
  rw [negativeLine_degree] at h
  convert h using 1; ring

theorem double_twist_degree_bound (A : LineBundle C.toVariety)
    (G : C.toScheme.Modules) [G.IsCoherent] (p i : ℕ) {t : ℕ}
    (φ : Fin t → (moduleNegativePower A.toModules (p+2*i) ⟶ G))
    (hφ : Epi (biproduct.desc φ)) :
    -A.degree * ((p : ℤ) + 2*(i : ℤ)) * (coherentRank G : ℤ) ≤ coherentDegree C G := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    coherent_generated_negative_degree C A G (p+2*i) φ hφ

end
end RationalCurves.JetAlgebra
