import RationalCurves.PullOpenGlobal

/-! Compare the two routes around the projective chart square
without replacing restrictions or pushforwards by identifications.
The chart and the closed immersion may be arbitrary morphisms here. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite
universe u
namespace RationalCurves.OnChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3300

variable {X Y Z J : Scheme.{u}} {M N : X.Modules}

variable (g : Z ⟶ Y) (j : Y ⟶ X)
  {L : Z.Modules} (φ : M ⟶ (pushforward (g ≫ j)).obj L)

def across : M ⟶ (pushforward j).obj ((pushforward g).obj L) :=
  φ ≫ (pushforwardComp g j).inv.app L

def toChart : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback j).obj M) ⟶ L :=
  adj g (adj j (across g j φ))

def read (U : X.Opens) (b : ⊤ ≤ g ⁻¹ᵁ j ⁻¹ᵁ U)
    (s : Γ((Scheme.Modules.pullback j).obj M,j ⁻¹ᵁ U)) : Γ(L,⊤) :=
  (toChart g j φ).app ⊤ (pullbackSectionsOn g _ (j ⁻¹ᵁ U) ⊤ b s)

theorem read_unit (U : X.Opens) (b : ⊤ ≤ g ⁻¹ᵁ j ⁻¹ᵁ U)
    (s : Γ(M,U)) :
    read g j φ U b (Tangent.along j M U s) = L.res b (φ.app U s) := by
  unfold read toChart
  rw [on_top,unit]
  rfl

theorem read_bijective [IsOpenImmersion g] (U : X.Opens) (b : ⊤ ≤ g ⁻¹ᵁ j ⁻¹ᵁ U)
    (hr : g.opensRange = j ⁻¹ᵁ U) [IsIso (toChart g j φ)] :
    Function.Bijective (read g j φ U b) :=
  (ProjectiveSections.app_bijective (toChart g j φ) ⊤).comp (open_top g _ hr b)

end
end RationalCurves.OnChart
