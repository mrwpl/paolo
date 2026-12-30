import RationalCurves.ConePointScale
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackFrameRankOne
import RationalCurves.DifferentialEvaluation

/-! Restricting a tuple expressed in a line frame, then pulling it to a
test scheme. Track both the scalar and the frame along composition. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open MiyaokaMori.DualPullback
open CategoryTheory.Limits
variable {X Y W : Scheme.{u}} (L : X.Modules) [L.IsLineBundle]
  {U : X.Opens} {V : W.Opens} {e : Γ(L,U)}

theorem frame_on {g : W ⟶ X} (h : V ≤ g ⁻¹ᵁ U) (he : IsFrame L U e) :
    IsFrame ((Scheme.Modules.pullback g).obj L) V (pullbackSectionsOn g L U V h e) :=
  (isFrame_unitSec_pullback g L he).restrict h

theorem twice (g : W ⟶ X) (f : Y ⟶ W) (h : V ≤ g ⁻¹ᵁ U)
    (a : ⊤ ≤ f ⁻¹ᵁ V) (b : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) (v : Γ(L,U)) :
    ((Scheme.Modules.pullbackComp f g).app L).hom.app ⊤
      (pullbackSectionsOn f _ V ⊤ a (pullbackSectionsOn g L U V h v)) =
        pullbackSectionsOn (f ≫ g) L U ⊤ b v := by
  let B := (Scheme.Modules.pullback g).obj L
  have h' : pullbackSectionsOn f B V ⊤ a (pullbackSectionsOn g L U V h v) =
      pullbackSectionsOn f B (g ⁻¹ᵁ U) ⊤ b (Tangent.along g L U v) := by
    have e' := pullbackSectionsOn_restrict f B b a h le_rfl (Tangent.along g L U v)
    exact e'.symm.trans (res_self _ _)
  rw [h']
  let α := (Scheme.Modules.pullbackComp f g).app L
  have ht : α.inv.app ⊤ (pullbackSectionsOn (f ≫ g) L U ⊤ b v) =
      pullbackSectionsOn f B (g ⁻¹ᵁ U) ⊤ b (Tangent.along g L U v) := by
    change α.inv.app ⊤ (((Scheme.Modules.pullback (f ≫ g)).obj L).res b
      (Tangent.along (f ≫ g) L U v)) = _
    rw [Pfaffian.res_apply]
    exact congrArg (fun x => ((Scheme.Modules.pullback f).obj B).res b x)
      (pullbackComp_inv_app_unit f g L U v)
  rw [← ht]
  exact congrArg (fun φ => φ.app ⊤ (pullbackSectionsOn (f ≫ g) L U ⊤ b v)) α.inv_hom_id

theorem transport_coeff {g : W ⟶ X} (f : Y ⟶ W) (b : Y ⟶ X) (hf : f ≫ g = b)
    (h : V ≤ g ⁻¹ᵁ U) (a : ⊤ ≤ f ⁻¹ᵁ V) (hb : ⊤ ≤ b ⁻¹ᵁ U)
    (x : Γ((Scheme.Modules.pullback g).obj L,⊤)) (r : Γ(W,V))
    (hx : ((Scheme.Modules.pullback g).obj L).res le_top x =
      r • pullbackSectionsOn g L U V h e) :
    ((Scheme.Modules.pullbackCongr hf).hom.app L).app ⊤
      (((Scheme.Modules.pullbackComp f g).app L).hom.app ⊤ (sectionPullbackAlong f x)) =
      (f.appLE V ⊤ a).hom r • pullbackSectionsOn b L U ⊤ hb e := by
  subst b
  have hx' : sectionPullbackAlong f x = pullbackSectionsOn f _ V ⊤ a
      (((Scheme.Modules.pullback g).obj L).res le_top x) := by
    have w := pullbackSectionsOn_restrict f ((Scheme.Modules.pullback g).obj L)
      (le_refl ⊤) a le_top le_rfl x
    refine Eq.trans ?_ w
    change sectionPullbackAlong f x =
      ((Scheme.Modules.pullback f).obj _).res le_rfl
        (((Scheme.Modules.pullback f).obj _).res le_rfl (sectionPullbackAlong f x))
    rw [res_self,res_self]
  rw [hx',hx,pullbackSectionsOn_smul_native,Scheme.Modules.Hom.app_smul,twice L g f h a hb]
  rfl

end Cone
end
end RationalCurves
