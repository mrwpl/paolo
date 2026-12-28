import RationalCurves.WedgeTransport

/-! Over the inverse image of the regular open the two exterior
quotients differ by an actual isomorphism of their targets. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Tangent
universe u
namespace RationalCurves.Wedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

variable {X Y C T : Scheme.{u}} (f : C ⟶ X) (j : T ⟶ C) (l : Y ⟶ X) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l) {M L : X.Modules} {D : Y.Modules} {S : C.Modules}
  (p : (Scheme.Modules.pullback l).obj M ⟶ D) (s : ℕ)
  (a : moduleExteriorPower Y D s ≅ (Scheme.Modules.pullback l).obj L)
  (φ : moduleExteriorPower X M s ⟶ L)
  (h : (Scheme.Modules.pullback l).map φ = quotient l p s a)

theorem natural (u : M ⟶ L) :
    (Scheme.Modules.pullback f).map (moduleExteriorMap X s u) ≫
      (moduleExteriorPullbackIso f L s).hom =
    (moduleExteriorPullbackIso f M s).hom ≫
      moduleExteriorMap C s ((Scheme.Modules.pullback f).map u) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply moduleExteriorPower_hom_ext
  intro A v
  change ((Scheme.Modules.pullback f).map (moduleExteriorMap X s u) ≫
      (moduleExteriorPullbackIso f L s).hom).app (f ⁻¹ᵁ A)
        (along f _ _ (moduleExteriorWedge X M s A v)) =
    ((moduleExteriorPullbackIso f M s).hom ≫
      moduleExteriorMap C s ((Scheme.Modules.pullback f).map u)).app (f ⁻¹ᵁ A)
        (along f _ _ (moduleExteriorWedge X M s A v))
  rw [Hom.comp_app,ConcreteCategory.comp_apply,along_map,moduleExteriorMap_wedge,along_wedge,
    Hom.comp_app,ConcreteCategory.comp_apply,along_wedge,moduleExteriorMap_wedge]
  congr 1
  funext z
  exact (along_map f u (v z)).symm

def alongCurve :
    moduleExteriorPower C ((Scheme.Modules.pullback f).obj M) s ⟶
      (Scheme.Modules.pullback f).obj L :=
  (moduleExteriorPullbackIso f M s).inv ≫ (Scheme.Modules.pullback f).map φ

variable (q : (Scheme.Modules.pullback f).obj M ⟶ S)
  (b : (Scheme.Modules.pullback j).obj S ≅ (Scheme.Modules.pullback g).obj D)
  (hb : (Scheme.Modules.pullback j).map q ≫ b.hom = BaseSquare.transported f j l g e M p)

def compare :
    (Scheme.Modules.pullback j).obj (moduleExteriorPower C S s) ≅
      (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj L) :=
  moduleExteriorPullbackIso j S s ≪≫ moduleExteriorIso T s b ≪≫
    (changeTarget f j l g e s a).symm

include h hb in
theorem agrees :
    (Scheme.Modules.pullback j).map (moduleExteriorMap C s q) ≫
      (compare f j l g e s a b).hom =
    (Scheme.Modules.pullback j).map (alongCurve f s φ) := by
  let F := Scheme.Modules.pullback j
  have hcomp : moduleExteriorMap T s (F.map q) ≫ (moduleExteriorIso T s b).hom =
      moduleExteriorMap T s (BaseSquare.transported f j l g e M p) := by
    rw [← hb]
    exact ((moduleExteriorFunctor T s).map_comp (F.map q) b.hom).symm
  apply (cancel_mono (changeTarget f j l g e s a).hom).mp
  simp only [compare,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc, natural j s q,Category.assoc,hcomp]
  unfold alongCurve
  rw [Functor.map_comp,Category.assoc,transport f j l g e p s a φ h,← Category.assoc,
    ← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]

end
end RationalCurves.Wedge
