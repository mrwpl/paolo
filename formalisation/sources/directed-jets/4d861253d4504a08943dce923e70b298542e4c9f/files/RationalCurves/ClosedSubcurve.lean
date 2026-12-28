import RationalCurves.FiniteCurveDegree
import MiyaokaMori.AlgebraicGeometry.Varieties.Dimension.Stacks02uzDimensionAux

/-! An integral closed curve inside an integral curve dominates it. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option maxRecDepth 3600

theorem dominant_subcurve {Z X : Scheme.{u}} [IsIntegral X] (i : Z ⟶ X)
    [IsClosedImmersion i] (hz : topologicalKrullDim Z = 1) (hx : topologicalKrullDim X = 1) :
    IsDominant i := by
  have hi := i.isClosedEmbedding
  rw [isDominant_iff,denseRange_iff_closure_range,hi.isClosed_range.closure_eq]
  by_contra ne
  have ht := topologicalKrullDim_lt_of_isClosed_of_ne_univ (m := 1)
    hi.isClosed_range ne (by rw [hx]; norm_num)
  let e := hi.isEmbedding.toHomeomorph
  have he := IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph
  rw [← he,hz] at ht
  exact (lt_irrefl (1 : WithBot ℕ∞)) (by simpa using ht)

end
end RationalCurves.CurveDegree
