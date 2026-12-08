import FanoThreefolds.PanelEPointNonzeroCompleteBase
import FanoThreefolds.PanelEResidualDoublePointProductBoundary
import FanoThreefolds.PanelEResidualDoublePointContradiction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

namespace FanoThreefolds.PanelE
attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The double-point obstruction over the original complex threefold follows
from degree-one vanishing on the minimal centre of its product with the line. -/
theorem complex_anticanonical_no_doubled_point_of_lcH1
    (vanish : MinimalCentreFirstCohomologyStatement)
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) [pr : IsProjectiveVariety ℂ s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    Scheme.Modules.IsAmple X A → topologicalKrullDim (fixedCompleteBaseIdeal A).subscheme ≤ 1 →
    ∀ x : X, IsClosed ({x} : Set X) →
      ¬ AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤
        maximalIdeal (X.presheaf.stalk x)^2 := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsProper s := isProper_of_isProjectiveMorphism s pr.isProjective
  refine fun ample small x closed twice => ?_
  obtain ⟨v, nz⟩ := exists_nonzero_of_complete_base_dimension_lt A
    (small.trans_lt (by rw [dim]; decide))
  have datum : HasDoublePointAmbientBoundary s A (fixedCompleteBaseIdeal A) :=
    doublePoint_product_has_ambient_boundary s dim ample x closed twice v nz
  exact doublePoint_ambient_boundary_impossible vanish s A ample small datum

end FanoThreefolds.PanelE
