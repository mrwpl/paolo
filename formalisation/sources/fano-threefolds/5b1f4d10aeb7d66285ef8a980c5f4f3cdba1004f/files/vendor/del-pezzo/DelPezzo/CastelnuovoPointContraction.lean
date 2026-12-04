import DelPezzo.PointBlowdownH1
import DelPezzo.PointBlowdownBicanonical
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.DenseOpenIso

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

/-- Contract a given minus-one curve on a general surface satisfying the two
Castelnuovo vanishings. The same contraction witnesses birationality over k
and preserves both vanishings on its smooth projective integral target. -/
theorem castelnuovoPointContraction_proved : CastelnuovoPointContractionStatement.{u} := by
  intro k _ _ _ X sX hX
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX := ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  intro h₁ h₂ E hE
  obtain ⟨Y, sY, hY, π, hπ, hcon⟩ := exists_projective_pointBlowdown sX hX E hE
  letI : IsIntegral X := hX.1.toIsVariety.toIsIntegral
  letI : IsIntegral Y := hY.1.toIsVariety.toIsIntegral
  have hproj : IsProjective π := hπ.2.1
  haveI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  have hbir := MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hπ.2.2.1
  exact ⟨Y, sY, π, hY, hπ, hcon,
    birationalOver_of_isBirational sX sY π hbir hπ.1
      (Or.inl ⟨hproj.isProper.toLocallyOfFiniteType, inferInstance⟩),
    pointBlowdownH1Descent_proved k X Y sX sY hX hY E.idealSheaf π hπ h₁,
    pointBlowdownBicanonicalDescent_proved k X Y sX sY hX hY E.idealSheaf π hπ h₂⟩

end DelPezzo
