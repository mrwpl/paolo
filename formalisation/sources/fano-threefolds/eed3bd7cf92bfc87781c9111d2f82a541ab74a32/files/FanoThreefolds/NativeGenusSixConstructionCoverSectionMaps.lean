import FanoThreefolds.PanelEResidualSmallAmpleChartGenerator
import StacksFrontier.AlgebraicGeometry.SectionProduct.PullbackUnitComparisonSection
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartCocycleMatch

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

variable {X Y : Scheme.{u}} (π : X ⟶ Y) (H : Y.Modules) (L : X.Modules)

/-- The section map defined by pullback followed by a prescribed polarization isomorphism. -/
noncomputable def evenSectionMap (e : (Scheme.Modules.pullback π).obj H ≅ L) :
    H ⟶ (Scheme.Modules.pushforward π).obj L :=
  (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app H ≫ (Scheme.Modules.pushforward π).map e.hom

/-- A global section upstairs gives a map from the structure sheaf downstairs. -/
noncomputable def oddSectionMap (z : Γ(L, ⊤)) :
    Scheme.Modules.Hom (X := Y) (_root_.SheafOfModules.unit Y.ringCatSheaf)
      ((Scheme.Modules.pushforward π).obj L) :=
  _root_.SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom ≫
    (Scheme.Modules.pushforward π).map
      (L.unitHomEquiv.symm (Stacks.SheafOfModules.sectionsOfTopOfRingSheaf L z))

/-- Evaluation of the even map on local multiples of a global frame. -/
theorem evenSectionMap_on_chart (e : (Scheme.Modules.pullback π).obj H ≅ L)
    (V : Y.Opens) (U : X.Opens) (h : U ≤ π ⁻¹ᵁ V) (r : Γ(Y,V)) (s : Γ(H,⊤)) (t : Γ(L,⊤))
    (eq : e.hom.app ⊤ (pullbackGlobalSections π H s) = t) :
    L.presheaf.map (homOfLE h).op ((evenSectionMap π H L e).app V
      (r • H.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s)) =
        π.appLE V U h r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t := by
  let P := (Scheme.Modules.pullback π).obj H
  have restrict : P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (pullbackGlobalSections π H s) =
      pullbackSectionHom π H V U h (H.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) := by
    rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom π H (by simp)]
    exact (Stacks.AlgebraicGeometry.ProjChartCocycleMatch.resTop_pullbackSectionHom π H ⊤
      (by simp) (by simp) (le_top : U ≤ ⊤) s).trans
        (pullbackSectionHom_map π H ⊤ V le_top U h (by simp) s).symm
  let u := H.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s
  have localMap : L.presheaf.map (homOfLE h).op ((evenSectionMap π H L e).app V (r • u)) =
      e.hom.app U (pullbackSectionHom π H V U h (r • u)) :=
    (PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op
      (((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app H).app V (r • u))).symm
  have frame : e.hom.app U (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (pullbackGlobalSections π H s)) = L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t :=
    (PresheafOfModules.naturality_apply e.hom.val (homOfLE (le_top : U ≤ ⊤)).op
      (pullbackGlobalSections π H s)).trans
      (congrArg (fun x : Γ(L,⊤) => L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op x) eq)
  refine localMap.trans ?_
  rw [pullbackSectionHom_smul π H V U h r u, Scheme.Modules.Hom.app_smul]
  exact congrArg (fun x : Γ(L,U) => π.appLE V U h r • x)
    ((congrArg (fun x : Γ(P,U) => e.hom.app U x) restrict.symm).trans frame)

theorem oddSectionMap_on_chart (z : Γ(L,⊤)) (V : Y.Opens) (U : X.Opens)
    (h : U ≤ π ⁻¹ᵁ V) (r : Γ(Y,V)) :
    L.presheaf.map (homOfLE h).op ((oddSectionMap π L z).app V r) =
      π.appLE V U h r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op z := by
  let σ := Stacks.SheafOfModules.sectionsOfTopOfRingSheaf L z
  have hz := Stacks.SheafOfModules.sectionsOfTopOfRingSheaf_eval_top L z
  have ev : (oddSectionMap π L z).app V r =
      π.app V r • L.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ V ≤ ⊤)).op z :=
    (Scheme.Modules.unitHomEquiv_symm_app_apply L σ (π ⁻¹ᵁ V) (π.app V r)).trans
      (congrArg (fun x : Γ(L,⊤) => π.app V r •
        L.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ V ≤ ⊤)).op x) hz)
  rw [ev, Scheme.Modules.map_smul]
  exact congrArg (fun x : Γ(L,U) => π.appLE V U h r • x)
    ((L.val.map_comp_apply (homOfLE (le_top : π ⁻¹ᵁ V ≤ ⊤)).op (homOfLE h).op z).symm)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
