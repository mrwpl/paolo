import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ContractedDegree

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace FanoThreefolds.PanelE

universe u

/-- Equal degrees on a proper curve remain equal after pullback to any proper integral
curve over the same field, including one mapped to a single point. -/
theorem steinCurve_equalDegree_on_curve {k : Type u} [Field k] {T C : Scheme.{u}}
    (q : T ⟶ Spec (.of k)) (p : C ⟶ Spec (.of k)) [IsProper q] [IsCurve k q]
    [IsProper p] [IsCurve k p] (v : T ⟶ C) (tri : v ≫ p = q)
    (dt : topologicalKrullDim T ≤ 1) (dc : topologicalKrullDim C ≤ 1)
    (L N : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N]
    (deg : invertibleCurveDegree k p dc L = invertibleCurveDegree k p dc N) :
    invertibleCurveDegree k q dt ((Scheme.Modules.pullback v).obj L) =
      invertibleCurveDegree k q dt ((Scheme.Modules.pullback v).obj N) := by
  by_cases constant : ∃ y : C, ∀ x : T, v.base x = y
  · obtain ⟨y, hy⟩ := constant
    exact (invertibleCurveDegree_pullback_eq_zero_of_forall_eq k q dt v L y hy).trans
      (invertibleCurveDegree_pullback_eq_zero_of_forall_eq k q dt v N y hy).symm
  · rw [invertibleCurveDegree_pullback_eq_degreeOver_mul k q p v tri constant L,
      invertibleCurveDegree_pullback_eq_degreeOver_mul k q p v tri constant N, deg]

/-- Test two pullbacks on the same curve in the total space. The test morphism may,
in particular, be the normalization of an integral closed curve followed by inclusion. -/
theorem steinCurve_degreeOn_pullbacks_eq {k : Type u} [Field k] {T S C : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (p : C ⟶ Spec (.of k)) [IsProper p] [IsCurve k p]
    (h : S ⟶ C) (tri : h ≫ p = s) (i : T ⟶ S) [IsProper (i ≫ s)] [IsCurve k (i ≫ s)]
    (dt : topologicalKrullDim T ≤ 1) (dc : topologicalKrullDim C ≤ 1)
    (L N : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N]
    (deg : invertibleCurveDegree k p dc L = invertibleCurveDegree k p dc N) :
    MMP.Mori.degreeOn k s i dt ((Scheme.Modules.pullback h).obj L) =
      MMP.Mori.degreeOn k s i dt ((Scheme.Modules.pullback h).obj N) := by
  have overBase : (i ≫ h) ≫ p = i ≫ s := by rw [Category.assoc, tri]
  letI : SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2
      ((Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback i).obj L) :=
    MMP.Mori.isInvertible_pullback_obj i ((Scheme.Modules.pullback h).obj L)
      (hL := MMP.Mori.isInvertible_pullback_obj h L)
  letI : SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2
      ((Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback i).obj N) :=
    MMP.Mori.isInvertible_pullback_obj i ((Scheme.Modules.pullback h).obj N)
      (hL := MMP.Mori.isInvertible_pullback_obj h N)
  exact (invertibleCurveDegree_eq_of_iso k (i ≫ s) dt
    ((Scheme.Modules.pullbackComp i h).app L)).trans
    ((steinCurve_equalDegree_on_curve (i ≫ s) p (i ≫ h) overBase dt dc L N deg).trans
      (invertibleCurveDegree_eq_of_iso k (i ≫ s) dt ((Scheme.Modules.pullbackComp i h).app N)).symm)

end FanoThreefolds.PanelE
