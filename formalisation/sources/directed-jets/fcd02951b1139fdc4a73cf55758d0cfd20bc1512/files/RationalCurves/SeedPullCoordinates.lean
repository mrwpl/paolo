import RationalCurves.AmbientFrame
import RationalCurves.EvaluationOnAffine
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesPullbackIdMonoidal

/-! Pullback of an actual section of a line bundle in specified
coordinates. In particular the identity pullback uses the identity
of the pseudofunctor, not a definitional identification. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {X Y : Scheme.{u}} (L : X.Modules) (t : Γ(L,⊤))

theorem top_restrict (f : Y ⟶ X) {U : X.Opens} {A : Y.Opens} (a : A ≤ f ⁻¹ᵁ U) :
    ((Scheme.Modules.pullback f).obj L).res (le_top : A ≤ ⊤) (sectionPullbackAlong f t) =
      pullbackSectionsOn f L U A a (L.res le_top t) := by
  let B := (Scheme.Modules.pullback f).obj L
  have e : pullbackUnitHom f L U (L.res le_top t) =
      B.res (le_top : f ⁻¹ᵁ U ≤ ⊤) (sectionPullbackAlong f t) :=
    pullbackUnitHom_restrict f L le_top t
  change B.res _ _ = B.res a (pullbackUnitHom f L U (L.res le_top t))
  rw [e,B.res_res]

theorem id_transfer :
    ((pullbackId X).inv.app L).app ⊤ t = sectionPullbackAlong (𝟙 X) t := by
  apply (ProjectiveSections.app_bijective ((pullbackId X).hom.app L) ⊤).injective
  have e : ((pullbackId X).hom.app L).app ⊤ (((pullbackId X).inv.app L).app ⊤ t) = t :=
    congrArg (fun g : L ⟶ L => g.app ⊤ t) ((pullbackId X).inv_hom_id_app L)
  exact e.trans (pullbackId_hom_app_unit_app_apply X L ⊤ t).symm

end
end RationalCurves.Cone
