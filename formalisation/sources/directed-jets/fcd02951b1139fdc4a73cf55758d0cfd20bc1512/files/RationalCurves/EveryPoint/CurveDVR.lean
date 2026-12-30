import RationalCurves.EveryPoint.StalkEvaluation
import MiyaokaMori.AlgebraicGeometry.Divisors.OrderOfVanishing.OrdZeroStalkUnit
import MiyaokaMori.AlgebraicGeometry.Varieties.Dimension.PointClosureKrullDim
import MiyaokaMori.AlgebraicGeometry.Varieties.Smooth.Stacks056s
import MiyaokaMori.AlgebraicGeometry.Blowup.StrictTransformSmoothRational

/-! The generic stalk on a fibre curve in a smooth surface is a DVR.
Use its actual surjection to the curve field, including when the
scheme-theoretic fibre has higher multiplicity along the curve. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
variable {K : Type u} [Field K] (S : SmoothProjectiveSurface K)
    (D : IntegralCurve K S.toScheme)

theorem curve_coheight :
    Order.coheight (D.ι (genericPoint D.carrier)) = 1 := by
  have : IsProper (overField K D.carrier) := D.isProper
  have hh := height_add_coheight_eq_of_locallyOfFiniteType (k := K) D.carrier 1
    (by simpa using (show topologicalKrullDim D.carrier = 1 from D.dim_eq_one)) (genericPoint D.carrier)
  have hzero : Order.coheight (genericPoint D.carrier) = 0 :=
    Order.coheight_eq_zero.mpr (isMax_top (α := D.carrier))
  rw [hzero,add_zero,Nat.cast_one] at hh
  have hdim : topologicalKrullDim S.toScheme = (↑(2 : ℕ) : WithBot ℕ∞) := by
    simpa [SmoothProjectiveSurface.toVariety,S.dim_eq_two] using S.toVariety.dim_spec
  have : IsProper (overField K S.toScheme) :=
    IsProjectiveOver.isProper S.toSmoothProjectiveVariety.projective
  have hs := height_add_coheight_eq_of_locallyOfFiniteType (k := K) S.toScheme 2 hdim
    (D.ι (genericPoint D.carrier))
  rw [D.ι.height_of_isClosedImmersion,hh] at hs
  apply ENat.add_right_injective_of_ne_top (n := 1) (by simp)
  exact hs.trans (by norm_num)

theorem curve_stalk :
    IsDiscreteValuationRing (S.toScheme.presheaf.stalk (D.ι (genericPoint D.carrier))) := by
  have : S.toScheme.IsRegular :=
    isRegular_of_smoothOver S.toScheme S.toSmoothProjectiveVariety.smooth
  exact Scheme.isDiscreteValuationRing_stalk_of_isRegular _ (curve_coheight S D)

end EveryPoint
end
end RationalCurves
