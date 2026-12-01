import Negativity.SurfaceExceptionalFiberClosure

/-! The actual closed carrier of a point's scheme-theoretic image in a
residue-field fiber is its topological specialization closure. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

theorem fiberPointClosure_range_eq_closure
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (y : Y) :
    Set.range (f.asFiberHom y).imageι =
      closure ({f.asFiber y} : Set (f.fiber (f y))) := by
  haveI : IsProper (f.fiberToSpecResidueField (f y)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField (f y))) inferInstance
  letI : QuasiSeparatedSpace (f.fiber (f y)) :=
    quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField (f y))
  calc
    Set.range (f.asFiberHom y).imageι = (f.asFiberHom y).ker.support :=
      Scheme.IdealSheafData.range_subschemeι _
    _ = closure (Set.range (f.asFiberHom y)) := (f.asFiberHom y).support_ker
    _ = closure ({f.asFiber y} : Set (f.fiber (f y))) := by
      rw [f.range_asFiberHom]

end Negativity
