import DelPezzo.MinimalReductionProposal

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo.CastelnuovoSurface

/-- The specified blowdown of the specified minus-one curve gives a point step between
these surfaces. The same morphism witnesses the exceptional contraction and birationality
over the ground field. -/
theorem pointStep_of_isPointBlowdown {k : Type u} [Field k] [IsAlgClosed k]
    (A B : CastelnuovoSurface k) (E : MMP.Mori.PrimeDivisor A.X) (π : A.X ⟶ B.X) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    MMP.Mori.IsMinusOneCurve A.s E → IsPointBlowdown A.s B.s E.idealSheaf π → A.PointStep B := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  change MMP.Mori.IsMinusOneCurve A.s E → IsPointBlowdown A.s B.s E.idealSheaf π → A.PointStep B
  intro hminus hπ
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  letI : Smooth B.s := B.surface.2.1
  have hcon : IsContractionOfExceptionalCurve E.idealSheaf π := by
    obtain ⟨y, hy, _, _, ⟨e, he, hD⟩, _⟩ := hπ.2.2.2.2
    let I := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds B.X)
    refine ⟨isNoetherian_of_locallyOfFiniteType B.s, y, hy,
      (isRegular_of_smooth_over_field B.s).isRegularLocalRing_stalk y,
      MMP.Mori.SurfaceAux.ringKrullDim_stalk_eq_two B.s B.surface.1.toIsVariety B.surface.2.2 y hy,
      ?_, e, he⟩
    change E.idealSheaf = I.comap π
    calc
      E.idealSheaf = (exceptionalIdeal I).comap e.hom := hD
      _ = I.comap (e.hom ≫ blowUpToBase I) := (Scheme.IdealSheafData.comap_comp ..).symm
      _ = I.comap π := congrArg I.comap he
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : IsIntegral B.X := B.surface.1.toIsVariety.toIsIntegral
  haveI : Finite (irreducibleComponents A.X) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  haveI : Finite (irreducibleComponents B.X) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  exact ⟨E, π, hminus, hπ, hcon, birationalOver_of_isBirational A.s B.s π
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hπ.2.2.1) hπ.1
    (Or.inl ⟨hπ.2.1.isProper.toLocallyOfFiniteType, inferInstance⟩)⟩

end DelPezzo.CastelnuovoSurface
