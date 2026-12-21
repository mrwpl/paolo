import FanoThreefolds.PanelEResidualSteinCurvePullbackDegree
import MMP.AlgebraicGeometry.Intersection.Nef

open AlgebraicGeometry CategoryTheory TopologicalSpace MMP.Mori

namespace FanoThreefolds.PanelE

universe u

/-- Relative to an arbitrary common Cartier summand, the two actual pullback
lines of the same degree determine numerically equivalent Cartier divisors on S. -/
theorem steinCurve_common_add_pullbacks_numericallyEquivalent
    {k : Type u} [Field k] {S C : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S]
    (s : S ⟶ Spec (.of k)) [QuasiCompact s] (p : C ⟶ Spec (.of k))
    [IsProper p] [AlgebraicGeometry.IsCurve k p] (h : S ⟶ C) (tri : h ≫ p = s)
    (dc : topologicalKrullDim C ≤ 1) (L N : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N]
    (deg : invertibleCurveDegree k p dc L = invertibleCurveDegree k p dc N)
    (D D' : Divisor S) (hd : D.IsCartier) (hd' : D'.IsCartier)
    (e : D.divisorialSheaf ≅ (Scheme.Modules.pullback h).obj L)
    (e' : D'.divisorialSheaf ≅ (Scheme.Modules.pullback h).obj N)
    (B : Divisor S) (hb : B.IsCartier) :
    (Divisor.toQDivisor (B + D)).NumericallyEquivalent k s (Divisor.toQDivisor (B + D')) := by
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  letI := hd.isInvertibleModule_divisorialSheaf
  letI := hd'.isInvertibleModule_divisorialSheaf
  refine ⟨QDivisor.isQCartier_toQDivisor (hb.add hd),
    QDivisor.isQCartier_toQDivisor (hb.add hd'), ?_⟩
  intro T i _ _ _ dt
  letI : AlgebraicGeometry.IsCurve k (i ≫ s) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := dt }
  have same : D.degreeOn k s i dt.le hd = D'.degreeOn k s i dt.le hd' :=
    (degreeOn_eq_of_iso k s i dt.le e).trans
      ((steinCurve_degreeOn_pullbacks_eq s p h tri i dt.le dc L N deg).trans
        (degreeOn_eq_of_iso k s i dt.le e').symm)
  rw [QDivisor.intersectionNumber_toQDivisor k s i dt.le (B + D) (hb.add hd),
    QDivisor.intersectionNumber_toQDivisor k s i dt.le (B + D') (hb.add hd'),
    Divisor.degreeOn_add k s i dt.le B D hb hd,
    Divisor.degreeOn_add k s i dt.le B D' hb hd', same]

end FanoThreefolds.PanelE
