import RationalCurves.JetAlgebra.FunctionBaseChange
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.RestrictToLambdaBundleFamilyTransition_PullbackSections

/-! Section formulas for the actual function base-change morphism.
The pullback comparison is tracked on local sections, not merely as an
abstract isomorphism. This is needed for the affine cone-coordinate
dictionary in the high/radial ideal calculation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem adjoint_pullbackUnitHom {Y X : Scheme.{u}} (f : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules} (φ : M ⟶ (pushforward f).obj N)
    (U : X.Opens) (m : Γ(M,U)) :
    (((pullbackPushforwardAdjunction f).homEquiv _ _).symm φ).app (f ⁻¹ᵁ U)
        (pullbackUnitHom f M U m) = φ.app U m := by
  have h := (pullbackPushforwardAdjunction f).homEquiv_unit M N
    (((pullbackPushforwardAdjunction f).homEquiv _ _).symm φ)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg (fun ψ : M ⟶ (pushforward f).obj N => ψ.app U m) h.symm

theorem pullbackUnitIso_on_section {Y X : Scheme.{u}} (f : Y ⟶ X)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (a : Γ(X,U)) :
    (pullbackUnitIso f).hom.app V
      (pullbackSectionsOn f (SheafOfModules.unit X.ringCatSheaf) U V h a) =
        (f.appLE U V h).hom a :=
  pullbackObjUnitToUnit'_app_pullbackSectionsOn f U V h a

variable {W Z Y X : Scheme.{u}} (g : W ⟶ Z) (p : Z ⟶ X) (q : W ⟶ Y) (f : Y ⟶ X)
  (h : g ≫ p = q ≫ f) {M : X.Modules}
  (φ : M ⟶ Scheme.QCAlgebra.pushforwardStructureSheaf.obj p)

theorem baseChangeFunctionHom_unit (U : X.Opens) (m : Γ(M,U))
    (hg : q ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ g ⁻¹ᵁ (p ⁻¹ᵁ U)) :
    (baseChangeFunctionHom g p q f h φ).app (f ⁻¹ᵁ U) (pullbackUnitHom f M U m) =
      (g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ (f ⁻¹ᵁ U)) hg).hom (φ.app U m) := by
  let V := q ⁻¹ᵁ (f ⁻¹ᵁ U)
  have hqf : V ≤ (q ≫ f) ⁻¹ᵁ U := by rw [Scheme.Hom.comp_preimage]
  have hgp : V ≤ (g ≫ p) ⁻¹ᵁ U := by rw [h, Scheme.Hom.comp_preimage]
  unfold baseChangeFunctionHom
  rw [Adjunction.homEquiv_unit]
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app]
  change (baseChangeFunctionFunctional g p q f h φ).app V
    (pullbackUnitHom q ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U)
      (pullbackUnitHom f M U m)) = _
  rw [← pullbackSectionsOn_self q ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U)]
  simp only [baseChangeFunctionFunctional, Hom.comp_app, ConcreteCategory.comp_apply]
  erw [pullbackComp_hom_app_pullbackSectionsOn q f M U V le_rfl hqf m,
    pullbackCongr_hom_app_pullbackSectionsOn h.symm M U V hqf hgp m,
    pullbackComp_inv_app_pullbackSectionsOn g p M U V hg hgp m,
    pullback_map_app_pullbackSectionsOn_bc,
    adjoint_pullbackUnitHom, pullbackUnitIso_on_section]

theorem baseChangeFunctionHom_on_section (U : X.Opens) (V : Y.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : q ⁻¹ᵁ V ≤ g ⁻¹ᵁ (p ⁻¹ᵁ U)) (m : Γ(M,U)) :
    (baseChangeFunctionHom g p q f h φ).app V (pullbackSectionsOn f M U V hf m) =
      (g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ V) hg).hom (φ.app U m) := by
  have hg0 : q ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ g ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← h, Scheme.Hom.comp_preimage]
  have hq : q ⁻¹ᵁ V ≤ q ⁻¹ᵁ (f ⁻¹ᵁ U) := (TopologicalSpace.Opens.map q.base).monotone hf
  rw [pullbackSectionsOn_apply, app_res', baseChangeFunctionHom_unit g p q f h φ U m hg0]
  change (W.presheaf.map (homOfLE hq).op).hom
    ((g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ (f ⁻¹ᵁ U)) hg0).hom (φ.app U m)) = _
  exact congrArg (fun ψ : Γ(Z,p ⁻¹ᵁ U) ⟶ Γ(W,q ⁻¹ᵁ V) => ψ.hom (φ.app U m))
    (g.appLE_map hg0 (homOfLE hq).op)

end
end RationalCurves.JetAlgebra
