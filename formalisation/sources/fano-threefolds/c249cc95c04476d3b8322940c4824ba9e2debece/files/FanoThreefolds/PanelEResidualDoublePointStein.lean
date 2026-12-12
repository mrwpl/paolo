import FanoThreefolds.PanelEResidualDoublePointDatum
import FanoThreefolds.PanelEResidualProperCentreVariety
import FanoThreefolds.PanelEPointCentreGeometry
import FanoThreefolds.PanelEResidualProductGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MMP.Mori

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- The Stein curve and the centre gap give a Cartier divisor on the actual
centre with nonzero first cohomology. -/
theorem doublePointCentre_exists_cartier_with_H1 {X Y Q : Scheme.{0}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral Q] [IsNormal Q] (s : X ⟶ Spec (.of ℂ)) [IsProper s]
    (f : Y ⟶ X) (i : Q ⟶ Y) [IsClosedImmersion i]
    [AlgebraicGeometry.IsVariety ℂ ((i ≫ f) ≫ s)] [IsProper ((i ≫ f) ≫ s)]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (I : X.IdealSheafData)
    {D K : Divisor Y} {B : QDivisor Y} (boundary : DoublePointBoundary s f A I D K B)
    (ample : Scheme.Modules.IsAmple X A) (small : topologicalKrullDim I.subscheme ≤ 1)
    (inside : Set.range (i ≫ f) ⊆ (I.support : Set X))
    (zero : Subsingleton Γ((Scheme.Modules.pullback (i ≫ f)).obj A, ⊤)) :
    ∃ N : Q.CartierDivisor, DoublePointCartierGap K B i N ∧
      ¬ IsZero (Hgroup Q.ringCatSheaf ⊤ 1 (MMP.CartierDivisor.sheaf N)) := by
  obtain ⟨C, h, b, fac, intC, gor, proper, dc, stein, amp, none, nz⟩ :=
    sectionlessCentre_projects_through_SteinCurve s (i ≫ f) A ample I small inside zero
  letI : IsIntegral C := intC
  letI : IsGorenstein C := gor
  letI : IsProper (b ≫ s) := proper
  letI : AlgebraicGeometry.IsCurve ℂ (b ≫ s) :=
    { toIsVariety := isVariety_of_integral_proper (b ≫ s) intC proper
      topologicalKrullDim_eq_one := dc }
  letI : IsIso h.c := stein
  obtain ⟨N, ⟨e⟩, gap⟩ := boundary.centreGap C Q b dc i h fac amp none
  exact ⟨N, gap, fun hN => nz (residualCentre_cartier_cohomology N _ e 1 hN)⟩

end FanoThreefolds.PanelE
