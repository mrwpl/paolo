import RationalCurves.ExtendDeterminant
import RationalCurves.SquareTransport
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorDualComparisonIsoExt

/-! Test arrows out of the twice pulled-back exterior power on
wedges over the original base. Keep track of the opens on both
sides of the square, including the restrictions of those wedges. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback RationalCurves.Tangent
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3600

variable {X Y C T : Scheme.{u}} (f : C ⟶ X) (j : T ⟶ C) (l : Y ⟶ X) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l) (M : X.Modules) (s : ℕ) (U : X.Opens)

theorem twice_ext {D : T.Modules}
    {p q : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj
      (moduleExteriorPower X M s)) ⟶ D}
    (h : ∀ (A : X.Opens) (v : Fin s → Γ(M,A)),
      p.app (j ⁻¹ᵁ f ⁻¹ᵁ A) (along j _ _ (along f _ _ (moduleExteriorWedge X M s A v))) =
      q.app (j ⁻¹ᵁ f ⁻¹ᵁ A) (along j _ _ (along f _ _ (moduleExteriorWedge X M s A v)))) :
    p = q := by
  apply ((pullbackPushforwardAdjunction j).homEquiv _ _).injective
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply moduleExteriorPower_hom_ext
  intro A v
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,
    Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  exact h A v

theorem along_twice (c : j ⁻¹ᵁ f ⁻¹ᵁ U ≤ g ⁻¹ᵁ l ⁻¹ᵁ U) (v : Γ(M,U)) :
    (BaseSquare.carry f j l g e M).hom.app (j ⁻¹ᵁ f ⁻¹ᵁ U)
        (along j _ _ (along f _ _ v)) =
      pullbackSectionsOn g _ (l ⁻¹ᵁ U) _ c (along l M U v) := by
  have a := BaseSquare.carry_on f j l g e M le_rfl le_rfl c v
  have b {A B : Scheme.{u}} (u : A ⟶ B) (N : B.Modules) (W : B.Opens) (t : Γ(N,W)) :
      pullbackSectionsOn u N W (u ⁻¹ᵁ W) le_rfl t = along u N W t := res_self _ _
  rw [b j,b f] at a
  exact a

theorem along_wedge (v : Fin s → Γ(M,U)) :
    (moduleExteriorPullbackIso f M s).hom.app (f ⁻¹ᵁ U)
      (along f _ _ (moduleExteriorWedge X M s U v)) =
      moduleExteriorWedge C _ s (f ⁻¹ᵁ U) (fun t => along f M U (v t)) :=
  moduleExteriorPullbackComparison_wedge f M s U v

theorem smaller_wedge {A : C.Opens} (a : A ≤ f ⁻¹ᵁ U) (v : Fin s → Γ(M,U)) :
    (moduleExteriorPullbackIso f M s).hom.app A
      (pullbackSectionsOn f _ U A a (moduleExteriorWedge X M s U v)) =
      moduleExteriorWedge C _ s A (fun t => pullbackSectionsOn f M U A a (v t)) := by
  change (moduleExteriorPullbackIso f M s).hom.app A
    (((Scheme.Modules.pullback f).obj _).res a (along f _ U (moduleExteriorWedge X M s U v))) = _
  rw [Pfaffian.res_apply,along_wedge]
  exact moduleExteriorWedge_restrict C _ s (homOfLE a) _

end
end RationalCurves.Wedge
