import RationalCurves.ProductDivisor
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.CurveModuleDegree
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.LineSectionCartierNonnegative
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.LineBundleTensorPower

/-! Use the degree of the Cartier divisor of a rational section,
independent of section and frames. The comparison of rank-one
frames and coefficients adapts RationalSectionDegree.lean from
MiyaokaMori, 19bb10861c147ef393d002cdb03489130b653880,
AlgebraicGeometry/Divisors/Degree (Apache-2.0). -/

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

theorem rank : IsLocallyFreeRank C M 1 := by
  constructor
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := SheafOfModules.IsLineBundle.locally_trivial (M := M) x
  exact ⟨U,hx,⟨e ≪≫ (LineGenericCoordinates.moduleFreeOneIsoUnit U.toScheme).symm⟩⟩

def deg : ℤ := (exists_curveModuleDegree C M hC (rank C M)).choose

theorem spec : HasCurveModuleDegree C M (deg C hC M) :=
  (exists_curveModuleDegree C M hC (rank C M)).choose_spec

theorem congr (e : M ≅ N) : deg C hC M = deg C hC N :=
  curveModuleDegree_value_unique C M (spec C hC M)
    ((curveModuleDegree_iso_iff C M N e _).mpr (spec C hC N))

def presentation (s : M.presheaf.stalk (genericPoint C.scheme)) (hs : s ≠ 0) :
    LineCartierPresentation C M s :=
  Classical.choice (AlgebraicGeometry.Divisors.exists_lineCartierPresentation C M
    (rank C M) s hs)

theorem value {s : M.presheaf.stalk (genericPoint C.scheme)} (P : LineCartierPresentation C M s) :
    deg C hC M = rawZeroCycleDegree C.toBase (P.cartier.zeroCycle hC) :=
  curveModuleDegree_value_unique C M (spec C hC M)
    (hasCurveModuleDegree_of_presentation C M hC s P)

theorem coeff {s : M.presheaf.stalk (genericPoint C.scheme)} (P : LineCartierPresentation C M s)
    (x : C.scheme) :
    P.cartier.coefficient x = rationalSectionOrd M s x := by
  have hx := P.cartier.indexAt_mem x
  rw [P.cartier.coefficient_eq_ord_of_mem x _ hx,P.equation_eq _ ⟨⟨x,hx⟩⟩]
  exact (rationalSectionOrd_eq_ord_genericCoordinate' M _ x hx (P.frame _) s).symm

end
end RationalCurves.CurveDegree
