import FanoThreefolds.IntrinsicFixedDivisors
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Properties.Dimension

open AlgebraicGeometry CategoryTheory
namespace FanoThreefolds.PanelE
attribute [local instance] recognitionDivisorInvertible

/-- If the complete base subscheme has strictly smaller dimension than the ambient
scheme, the line bundle has a nonzero actual global section. -/
theorem exists_nonzero_of_complete_base_dimension_lt {X : Scheme} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L]
    (lower : topologicalKrullDim (fixedCompleteBaseIdeal L).subscheme < topologicalKrullDim X) :
    ∃ s : Γ(L,⊤), s ≠ 0 := by
  classical
  by_contra! zero
  let I := fixedCompleteBaseIdeal L
  have bot : I = ⊥ := le_antisymm (iSup_le fun s => by rw [zero s,AlgebraicGeometry.zeroScheme_zero] <;> exact bot_le) bot_le
  letI : IsIso I.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (I.ker_subschemeι.trans bot)
  exact lower.ne (IsHomeomorph.topologicalKrullDim_eq _ I.subschemeι.homeomorph.isHomeomorph)

end FanoThreefolds.PanelE
