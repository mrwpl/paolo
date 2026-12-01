import Negativity.FiniteMapDegreeSemanticNormalizationChartTransition

/-! The directed affine cover's transition, transported to actual preimage opens. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem directedAffinePullbackTransition_restrict
    {X B : Scheme.{u}} (g : X ⟶ B)
    {U V : B.affineOpens} (i : U ⟶ V) :
    (pullbackRestrictIsoRestrict g U.1).inv ≫
      Scheme.Cover.trans (B.directedAffineCover.pullback₁ g) i ≫
        (pullbackRestrictIsoRestrict g V.1).hom =
      X.homOfLE (g.preimage_mono i.le) := by
  have hi : i = homOfLE i.le := Subsingleton.elim _ _
  have htrans : Scheme.Cover.trans (B.directedAffineCover.pullback₁ g) i =
      pullback.map g (B.directedAffineCover.f U) g (B.directedAffineCover.f V)
        (𝟙 X) (Scheme.Cover.trans B.directedAffineCover i) (𝟙 B)
        (by simp) (by simpa only [Category.comp_id] using
          (B.directedAffineCover.trans_map i).symm) := rfl
  rw [← cancel_mono (Scheme.Opens.ι _)]
  rw [htrans]
  rw [Category.assoc]
  rw [Category.assoc]
  rw [pullbackRestrictIsoRestrict_hom_ι]
  simp

end Negativity
