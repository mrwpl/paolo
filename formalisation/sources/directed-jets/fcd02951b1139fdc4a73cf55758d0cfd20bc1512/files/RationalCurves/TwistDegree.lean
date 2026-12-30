import RationalCurves.DeterminantOfTwist
import RationalCurves.DegreeTensor

/-! Additivity of degree on the determinant after twisting. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection AlgebraicGeometry.Divisors
universe u
namespace RationalCurves.Twist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

theorem line {X : Scheme.{u}} {M : X.Modules} {r : ℕ} (hr : BundleRank M r) :
    (moduleExteriorPower X M r).IsLineBundle := by
  apply (isLineBundle_iff_exists_frame _).mpr
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := hr x
  exact ⟨U,hx,_,b.detChart.isFrame⟩

open CurveDegree

variable {K : Type u} [Field K] (C : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral C.scheme] [IsNoetherian C.scheme] [IsProper C.toBase]
  (hC : topologicalKrullDim C.scheme ≤ 1)
  {M : C.scheme.Modules} {r : ℕ} (L : C.scheme.Modules) [L.IsLineBundle]

theorem degree (hr : BundleRank M r) :
    letI := line hr
    letI := line (rank (L := L) hr)
    deg C hC (moduleExteriorPower C.scheme (moduleTensor M L) r) =
      deg C hC (moduleExteriorPower C.scheme M r) + (r : ℤ) * deg C hC L := by
  letI := line hr
  letI := line (rank (L := L) hr)
  have e := CurveDegree.congr C hC _ _ (determinant L hr)
  change _ = deg C hC (Scheme.Modules.tensor (moduleExteriorPower C.scheme M r) (moduleTensorPower L r)) at e
  rw [CurveDegree.add,CurveDegree.power] at e
  exact e

end
end RationalCurves.Twist
