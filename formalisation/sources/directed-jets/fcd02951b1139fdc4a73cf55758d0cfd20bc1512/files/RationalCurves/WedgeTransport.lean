import RationalCurves.WedgeBaseSquare

/-! Compare the two ways of taking a determinant after the square.
Only the quotient formula on the open is required. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback RationalCurves.Tangent
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3900

variable {X Y C T : Scheme.{u}} (f : C ⟶ X) (j : T ⟶ C) (l : Y ⟶ X) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l) {M L : X.Modules} {D : Y.Modules}
  (p : (Scheme.Modules.pullback l).obj M ⟶ D) (s : ℕ)
  (a : moduleExteriorPower Y D s ≅ (Scheme.Modules.pullback l).obj L)
  (φ : moduleExteriorPower X M s ⟶ L)
  (h : (Scheme.Modules.pullback l).map φ = quotient l p s a)

def changeTarget :
    (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj L) ≅
      moduleExteriorPower T ((Scheme.Modules.pullback g).obj D) s :=
  BaseSquare.carry f j l g e L ≪≫ (Scheme.Modules.pullback g).mapIso a.symm ≪≫
    moduleExteriorPullbackIso g D s

include h in
theorem onWedge (U : X.Opens) (v : Fin s → Γ(M,U)) :
    a.inv.app (l ⁻¹ᵁ U) (along l L U (φ.app U (moduleExteriorWedge X M s U v))) =
      moduleExteriorWedge Y D s (l ⁻¹ᵁ U)
        (fun z => p.app (l ⁻¹ᵁ U) (along l M U (v z))) := by
  rw [← along_map, h, quotient, Hom.comp_app,ConcreteCategory.comp_apply,along_wedge,
    Hom.comp_app,ConcreteCategory.comp_apply,moduleExteriorMap_wedge,modIso_inv_app_hom_app]
  rfl

theorem transported_point (U : X.Opens) (c : j ⁻¹ᵁ f ⁻¹ᵁ U ≤ g ⁻¹ᵁ l ⁻¹ᵁ U) (v : Γ(M,U)) :
    (BaseSquare.transported f j l g e M p).app (j ⁻¹ᵁ f ⁻¹ᵁ U)
      (along j _ _ (along f _ _ v)) =
    pullbackSectionsOn g D (l ⁻¹ᵁ U) _ c (p.app _ (along l M U v)) := by
  rw [BaseSquare.transported,Hom.comp_app,ConcreteCategory.comp_apply,
    along_twice f j l g e M U c,pull_map]

include h in
theorem transport :
    (Scheme.Modules.pullback j).map ((Scheme.Modules.pullback f).map φ) ≫
        (changeTarget f j l g e s a).hom =
      (Scheme.Modules.pullback j).map (moduleExteriorPullbackIso f M s).hom ≫
        (moduleExteriorPullbackIso j _ s).hom ≫
        moduleExteriorMap T s (BaseSquare.transported f j l g e M p) := by
  apply twice_ext
  intro U v
  have c : j ⁻¹ᵁ f ⁻¹ᵁ U ≤ g ⁻¹ᵁ l ⁻¹ᵁ U := by
    change (j ≫ f) ⁻¹ᵁ U ≤ (g ≫ l) ⁻¹ᵁ U
    rw [e]
  simp only [changeTarget,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,
    Hom.comp_app,ConcreteCategory.comp_apply]
  rw [along_map,along_map,along_twice f j l g e L U c,pull_map,onWedge l p s a φ h,
    smaller_wedge,along_map,along_wedge,along_wedge,moduleExteriorMap_wedge]
  congr 1
  funext z
  exact (transported_point f j l g e p U c (v z)).symm

end
end RationalCurves.Wedge
