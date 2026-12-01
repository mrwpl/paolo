import Negativity.DegreeSemanticAmbientPullbackInvertible

/-! Restricting an ambient pullback to an affine source open removes the
affine-preimage condition from the local chart comparison. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem affineSource_preimage_chart_eq_top
    {C Y : Scheme.{u}} (i : C ⟶ Y)
    (W : Y.Opens) (V : C.Opens) (hV : V ≤ i ⁻¹ᵁ W) :
    (V.ι ≫ i) ⁻¹ᵁ W = ⊤ := by
  ext z
  constructor
  · intro _
    trivial
  · intro _
    exact hV z.2

theorem affineSource_preimage_chart_isAffine
    {C Y : Scheme.{u}} (i : C ⟶ Y)
    (W : Y.Opens) (V : C.affineOpens) (hV : V.1 ≤ i ⁻¹ᵁ W) :
    IsAffineOpen ((V.1.ι ≫ i) ⁻¹ᵁ W) := by
  rw [affineSource_preimage_chart_eq_top i W V.1 hV]
  letI : IsAffine V.1.toScheme := V.2
  exact isAffineOpen_top V.1.toScheme

end Negativity
