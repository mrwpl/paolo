import FanoThreefolds.PanelEPointProjAtlasGlobalRings
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The structure morphism of the projective scheme cut out by the given homogeneous
equations is locally of finite type over its coefficient field. -/
theorem atlasStructure_locallyOfFiniteType {k : Type u} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l)) :
    LocallyOfFiniteType (atlasStructure d F) := by
  letI : IsClosedImmersion (atlasInclusion d F) :=
    inferInstanceAs (IsClosedImmersion (quotientInclusion (equationsIdeal d F)))
  letI : LocallyOfFiniteType (atlasInclusion d F) := inferInstance
  letI : Smooth (projToSpecCoeff k n) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k n
  letI : LocallyOfFinitePresentation (projToSpecCoeff k n) := inferInstance
  letI : LocallyOfFiniteType (projToSpecCoeff k n) := inferInstance
  exact locallyOfFiniteType_comp (atlasInclusion d F) (projToSpecCoeff k n)

end FanoThreefolds.PanelE.PointProjAtlas
