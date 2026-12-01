import Negativity.DegreeLocalUnitSpread

/-! A rational regular unit is detected by any regular representative's
unit germ. This translates the Stacks chart coordinate into the project's
Cartier local-unit predicate. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem isUnit_germ_iff_isRegularUnitAt_germToFunctionField
    {Y : Scheme.{u}} [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (a : Γ(Y, U)) (z : Y) (hz : z ∈ U) :
    IsUnit (Y.presheaf.germ U z hz a) ↔
      IsRegularUnitAt (Y.germToFunctionField U a) z := by
  constructor
  · intro ha
    apply isRegularUnitAt_of_stalkUnit Y ha.unit
    rw [ha.unit_spec, Y.algebraMap_germ_eq_germToFunctionField hz a]
  · rintro ⟨V, hzV, b, hb, heq⟩
    letI : Nonempty V := ⟨⟨z, hzV⟩⟩
    have hbg : IsUnit (Y.presheaf.germ V z hzV b) :=
      hb.map (Y.presheaf.germ V z hzV).hom
    have heqg : Y.presheaf.germ U z hz a = Y.presheaf.germ V z hzV b := by
      apply IsFractionRing.injective (Y.presheaf.stalk z) Y.functionField
      rw [Y.algebraMap_germ_eq_germToFunctionField hz a,
        Y.algebraMap_germ_eq_germToFunctionField hzV b]
      exact heq.symm
    rw [heqg]
    exact hbg

end Negativity
