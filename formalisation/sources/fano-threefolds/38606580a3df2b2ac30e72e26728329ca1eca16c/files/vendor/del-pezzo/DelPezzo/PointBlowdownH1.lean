import DelPezzo.PointBlowdownProposal
import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LerayFirstCohomologyExactness

open CategoryTheory AlgebraicGeometry

universe u

namespace DelPezzo

/-- A point blowdown to a smooth surface identifies the pushforward of the
structure sheaf with the target structure sheaf. The first Leray edge map
therefore embeds the target's first cohomology into the source's. -/
theorem pointBlowdownH1Descent_proved : PointBlowdownH1Descent.{u} := by
  intro k _ _ _ X Y sX sY hX hY D π hπ hzero
  letI : IsIntegral X := hX.1.toIsVariety.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  letI : Smooth sY := hY.2.1
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field sY)
  have hproj : IsProjective π := hπ.2.1
  have hmod : IsModification π :=
    ⟨MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hπ.2.2.1,
      hproj.isProper, inferInstance⟩
  -- Restriction of scalars to k preserves the underlying cohomology carriers.
  change Subsingleton (structureSheafH1 X) at hzero
  change Subsingleton (structureSheafH1 Y)
  exact ⟨fun a b => leraySmulEdge_injective π hmod.isIso_c_of_isNormal_target
    (hzero.elim _ _)⟩

end DelPezzo
