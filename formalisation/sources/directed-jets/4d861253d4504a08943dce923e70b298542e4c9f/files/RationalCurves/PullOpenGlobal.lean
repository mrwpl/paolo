import RationalCurves.FrameInImage
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackUnitOpenImmersion

/-! Recover sections over a chart from global sections after the
open immersion. Track the adjunction transpose on an arbitrary
smaller open as well. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite
universe u
namespace RationalCurves.OnChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3300

variable {X Y Z J : Scheme.{u}} {M N : X.Modules}

def adj (f : Y ⟶ X) {L : Y.Modules} (φ : M ⟶ (pushforward f).obj L) :
    (Scheme.Modules.pullback f).obj M ⟶ L :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm φ

theorem unit (f : Y ⟶ X) {L : Y.Modules} (φ : M ⟶ (pushforward f).obj L)
    (U : X.Opens) (s : Γ(M,U)) :
    (adj f φ).app (f ⁻¹ᵁ U) (Tangent.along f M U s) = φ.app U s := by
  have h := (pullbackPushforwardAdjunction f).homEquiv_unit M L (adj f φ)
  unfold adj at h
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (fun ψ : M ⟶ (pushforward f).obj L => ψ.app U s) h.symm

theorem on_top (f : Y ⟶ X) {L : Y.Modules} (φ : M ⟶ (pushforward f).obj L)
    (U : X.Opens) (b : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) :
    (adj f φ).app ⊤ (pullbackSectionsOn f M U ⊤ b s) = L.res b (φ.app U s) := by
  change (adj f φ).app ⊤ (((Scheme.Modules.pullback f).obj M).res b
    (Tangent.along f M U s)) = _
  rw [Pfaffian.res_apply,unit]

theorem open_top (f : Y ⟶ X) [IsOpenImmersion f] (M : X.Modules)
    {U : X.Opens} (he : f.opensRange = U) (b : ⊤ ≤ f ⁻¹ᵁ U) :
    Function.Bijective (pullbackSectionsOn f M U ⊤ b) := by
  have ht := f.image_top_eq_opensRange.trans he
  clear he
  subst U
  have h := ProjectiveSections.app_bijective ((restrictFunctorIsoPullback f).app M).hom ⊤
  have eq : (fun s : Γ(M,f ''ᵁ ⊤) => (((restrictFunctorIsoPullback f).app M).hom.app ⊤).hom s) =
      (fun s => pullbackSectionsOn f M (f ''ᵁ ⊤) ⊤ b s) :=
    funext (restrictFunctorIsoPullback_hom_app_apply f M ⊤)
  exact (congrArg Function.Bijective eq).mp h

end
end RationalCurves.OnChart
