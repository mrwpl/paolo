import DelPezzo.MinimalDelPezzoProposal
import DelPezzo.MinimalDelPezzoPlane
import DelPezzo.MinimalDelPezzoProduct
import DelPezzo.MinimalDelPezzoSmallDegree

open CategoryTheory AlgebraicGeometry

universe u

namespace DelPezzo

/-- A minimal smooth projective integral del Pezzo surface over an algebraically
closed field of characteristic zero is isomorphic over that field to the
projective plane or to the product of two projective lines. -/
theorem minimalDelPezzoStatement_proved : MinimalDelPezzoStatement.{u} := by
  intro k _ _ _ X s hX
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  intro ample minimal
  let A : CastelnuovoSurface k := ⟨X, s, hX,
    (cohomologyStatement_proved k X s hX ample).1 1 (by decide),
    bicanonicalVanishingStatement_proved k X s hX ample⟩
  have hm : A.IsMinimal := minimal
  obtain ⟨K, hK, c, amp⟩ := ample
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  obtain ⟨C, hr, hs | hs⟩ := A.exists_square_zero_or_one_rational_prime hm K hK
    (A.primeDegree_neg_of_ample_neg K c amp) (A.hasCanonicalNegativeSmoothRationalPrime_of_minimal hm K hK)
  · exact Or.inr (A.iso_projectiveLineProduct_of_square_zero hm K hK c amp C hr hs)
  · exact Or.inl (A.exists_plane_iso_of_square_one hm C hr hs)

end DelPezzo
