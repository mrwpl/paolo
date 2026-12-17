import FanoThreefolds.PanelEResidualSteinCurveEffectivePoint
import FanoThreefolds.PanelEResidualSteinCurvePullbackNumerics
import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveAmple
import StacksFrontier.AlgebraicGeometry.InvertiblePushforwardPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MMP.Mori

namespace FanoThreefolds.PanelE

universe u

/-- Replace the actual pullback of the ample curve line by a sectionful divisor on the
smooth total space. Every fixed Cartier twist preserves the numerical equivalence, and
the difference of the new and old rational divisors is nef. -/
theorem steinCurve_exists_sectionful_numerical_replacement
    {k : Type u} [Field k] [IsAlgClosed k] {S C : Scheme.{u}}
    [IsLocallyNoetherian S] [IsNormal S] (s : S ⟶ Spec (.of k)) [IsSmoothVariety k s]
    (p : C ⟶ Spec (.of k)) [IsProper p] [AlgebraicGeometry.IsCurve k p] (h : S ⟶ C) [IsIso h.c]
    (tri : h ≫ p = s) (dc : topologicalKrullDim C ≤ 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] (ample : Scheme.Modules.IsAmple C L)
    (D : Divisor S) (repD : D.divisorialSheaf ≅ (Scheme.Modules.pullback h).obj L) :
    ∃ D' : Divisor S, D'.IsCartier ∧ Nontrivial Γ(D'.divisorialSheaf, ⊤) ∧
      (∀ R : Divisor S, (Divisor.toQDivisor (R + D')).NumericallyEquivalent k s
        (Divisor.toQDivisor (R + D))) ∧
      (Divisor.toQDivisor D' - Divisor.toQDivisor D).IsNef k s := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L :=
    (inferInstance : Stacks.Ample.IsInvertibleModule C L)
  let d := invertibleCurveDegree k p dc L
  have hd : 0 < d := (isAmple_iff_invertibleCurveDegree_pos k p dc L).1 ample
  obtain ⟨x, hx, hP, hdeg, hnz⟩ := exists_effective_pointMultiple_of_degree p dc d.toNat
  let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds C)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor P := hP
  letI powerCartier : Stacks.Divisors.IsEffectiveCartierDivisor (P ^ d.toNat) :=
    Stacks.Divisors.isEffectiveCartierDivisor_pow (I := P) hP d.toNat
  letI : Stacks.SheafOfModules.IsInvertible C.sheaf.obj (structureSheafRing C.toRingedSpace).property
      (Stacks.ClosedImmersion.idealSheaf (P ^ d.toNat).subschemeι.toLRSHom.toShHom) :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ powerCartier
  let N := Stacks.Divisors.divisorSheaf (P ^ d.toNat)
  letI : Stacks.Ample.IsInvertibleModule C N :=
    @Stacks.Divisors.isInvertible_divisorSheaf C (P ^ d.toNat) powerCartier
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N :=
    (inferInstance : Stacks.Ample.IsInvertibleModule C N)
  have sameDegree : invertibleCurveDegree k p dc N = d := hdeg.trans (Int.toNat_of_nonneg hd.le)
  obtain ⟨cart, _, _, _, represent, _⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k s
  obtain ⟨D', ⟨e'⟩⟩ := represent ((Scheme.Modules.pullback h).obj N) (MMP.Mori.isInvertible_pullback_obj h N)
  let pull := Stacks.NonvanishingPullback.pullbackGlobalSection h N
  have ip : Function.Injective pull := (Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c h N).1
  have he : IsIso (e'.inv.app (⊤ : S.Opens)) := inferInstance
  have ie : Function.Injective (e'.inv.app ⊤) := ((ConcreteCategory.isIso_iff_bijective _).mp he).1
  let a : Γ(N, ⊤) := Stacks.Divisors.divisorSheafGlobalSection (P ^ d.toNat)
  have sections : Nontrivial Γ(D'.divisorialSheaf, ⊤) :=
    ⟨⟨e'.inv.app ⊤ (pull a), e'.inv.app ⊤ (pull 0), ie.ne (ip.ne (show a ≠ 0 from hnz))⟩⟩
  have every (R : Divisor S) : (Divisor.toQDivisor (R + D')).NumericallyEquivalent k s
      (Divisor.toQDivisor (R + D)) :=
    steinCurve_common_add_pullbacks_numericallyEquivalent s p h tri dc N L sameDegree D' D
      (cart D') (cart D) e' repD R (cart R)
  have move : -D + D' = D' - D := by abel
  have trivial : (Divisor.toQDivisor D' - Divisor.toQDivisor D).IsNumericallyTrivial k s := by
    change (Divisor.toQDivisor D' - Divisor.toQDivisor D).NumericallyEquivalent k s 0
    simpa only [move, neg_add_cancel, map_sub, map_zero] using every (-D)
  obtain ⟨hc, hz⟩ := (QDivisor.isNumericallyTrivial_iff _).mp trivial
  exact ⟨D', cart D', sections, every, hc, fun T i _ _ _ dim => (hz T i dim).ge⟩

end FanoThreefolds.PanelE
