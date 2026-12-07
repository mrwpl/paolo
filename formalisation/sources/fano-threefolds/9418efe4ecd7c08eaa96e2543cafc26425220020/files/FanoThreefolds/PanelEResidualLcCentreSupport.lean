module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic

public section

open AlgebraicGeometry TopologicalSpace

universe u

namespace FanoThreefolds.PanelE.LcCentre

/-- The reduced induced scheme on an irreducible closed set is integral and has the given image. -/
theorem support_and_integral {X : Scheme.{u}} (W : IrreducibleCloseds X) :
    let Z : Closeds X := ⟨(W : Set X), W.isClosed⟩
    let I := Scheme.IdealSheafData.vanishingIdeal Z
    Set.range I.subschemeι = (W : Set X) ∧ IsIntegral I.subscheme := by
  let Z : Closeds X := ⟨(W : Set X), W.isClosed⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hRange : Set.range I.subschemeι = (W : Set X) :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
  have hIntegral : IsIntegral I.subscheme :=
    StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible Z W.isIrreducible
  exact ⟨hRange, hIntegral⟩

end FanoThreefolds.PanelE.LcCentre
