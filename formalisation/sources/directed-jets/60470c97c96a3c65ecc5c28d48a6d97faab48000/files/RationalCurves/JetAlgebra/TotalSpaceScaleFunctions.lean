import RationalCurves.JetAlgebra.ConeScalingNaturality
import MiyaokaMori.Paper.S3PositiveLine.JetNeighborhood.JetWeightComponentEqCoefficientFrameCoordinate
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.FrameTensorPowSection

/-! Linear coordinate functions under scalar multiplication of the actual
section represented by a total-space morphism. Only generic total-space
lemmas from the pinned supplier are used, without an MMSetup endpoint. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X : Scheme.{u}} (V : X.Modules) (T : Over X)

theorem tensorSections_smul_right_native {Y : Scheme.{u}} (A B : Y.Modules)
    (U : Y.Opens) (c : Γ(Y,U)) (s : Γ(A,U)) (t : Γ(B,U)) :
    tensorSections A B U s (c • t) = c • tensorSections A B U s t := by
  let A' := ((SheafOfModules.forget Y.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).obj A).obj (Opposite.op U)
  let B' := ((SheafOfModules.forget Y.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).obj B).obj (Opposite.op U)
  let c' : (Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj (Opposite.op U) := c
  let s' : A' := s
  let t' : B' := t
  have e : s' ⊗ₜ[(Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj (Opposite.op U)] (c' • t') =
      c' • (s' ⊗ₜ[(Y.presheaf ⋙ forget₂ CommRingCat RingCat).obj (Opposite.op U)] t') :=
    TensorProduct.tmul_smul _ _ _
  unfold tensorSections
  erw [e, _root_.map_smul, _root_.map_smul]

theorem functionalOfSection_app_smul
    (s : Γ((Scheme.Modules.pullback T.hom).obj V,⊤)) (a : Γ(T.left,⊤))
    (W : T.left.Opens) (ξ : Γ((Scheme.Modules.pullback T.hom).obj (dual V),W)) :
    (Scheme.totalSpace.functionalOfSection V T (a • s)).app W ξ =
      (T.left.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom a •
        (Scheme.totalSpace.functionalOfSection V T s).app W ξ := by
  rw [Scheme.totalSpace.functionalOfSection_app, Scheme.totalSpace.functionalOfSection_app,
    res_smul]
  erw [tensorSections_smul_right_native, Hom.app_smul, Hom.app_smul, Hom.app_smul]

theorem totalSpace_smul_linearFunction [V.IsLocallyFree] [V.IsFiniteType]
    (h : T ⟶ Scheme.totalSpace V) (a : Γ(T.left,⊤)) (U : X.Opens) (ξ : Γ(dual V,U)) :
    let h' := (Scheme.totalSpaceHomEquiv V T).symm (a • Scheme.totalSpaceHomEquiv V T h)
    h'.left.appLE ((Scheme.totalSpace V).hom ⁻¹ᵁ U) (T.hom ⁻¹ᵁ U)
        (Scheme.totalSpace.preimage_le_of_over V T h' U)
        (Scheme.totalSpace.linearFunction V U ξ) =
      (T.left.presheaf.map (homOfLE (show T.hom ⁻¹ᵁ U ≤ ⊤ from le_top)).op).hom a *
        h.left.appLE ((Scheme.totalSpace V).hom ⁻¹ᵁ U) (T.hom ⁻¹ᵁ U)
          (Scheme.totalSpace.preimage_le_of_over V T h U)
          (Scheme.totalSpace.linearFunction V U ξ) := by
  dsimp only
  erw [← Scheme.totalSpace.functionalOfHomCore_app_unit,
    ← Scheme.totalSpace.functionalOfSection_totalSpaceHomEquiv,
    Equiv.apply_symm_apply, functionalOfSection_app_smul,
    Scheme.totalSpace.functionalOfSection_totalSpaceHomEquiv,
    Scheme.totalSpace.functionalOfHomCore_app_unit]
  rfl

theorem appLE_restrict_apply {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (U : Z.Opens) (W W' : Y.Opens) (hW : W ≤ g ⁻¹ᵁ U) (h : W' ≤ W) (x : Γ(Z,U)) :
    (Y.presheaf.map (homOfLE h).op).hom ((g.appLE U W hW).hom x) =
      (g.appLE U W' (h.trans hW)).hom x :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map g hW (homOfLE h).op) x

theorem totalSpace_smul_linearFunctionOn [V.IsLocallyFree] [V.IsFiniteType]
    (h : T ⟶ Scheme.totalSpace V) (a : Γ(T.left,⊤)) (U : X.Opens) (ξ : Γ(dual V,U))
    (W : T.left.Opens) (hW : W ≤ T.hom ⁻¹ᵁ U) :
    let h' := (Scheme.totalSpaceHomEquiv V T).symm (a • Scheme.totalSpaceHomEquiv V T h)
    h'.left.appLE ((Scheme.totalSpace V).hom ⁻¹ᵁ U) W
        (hW.trans (Scheme.totalSpace.preimage_le_of_over V T h' U))
        (Scheme.totalSpace.linearFunction V U ξ) =
      (T.left.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom a *
        h.left.appLE ((Scheme.totalSpace V).hom ⁻¹ᵁ U) W
          (hW.trans (Scheme.totalSpace.preimage_le_of_over V T h U))
          (Scheme.totalSpace.linearFunction V U ξ) := by
  have e := congrArg (fun z : Γ(T.left,T.hom ⁻¹ᵁ U) =>
      (T.left.presheaf.map (homOfLE hW).op).hom z)
    (totalSpace_smul_linearFunction V T h a U ξ)
  dsimp only at e ⊢
  simp only [map_mul] at e
  erw [appLE_restrict_apply, appLE_restrict_apply] at e
  have ec : (T.left.presheaf.map (homOfLE hW).op).hom
      ((T.left.presheaf.map (homOfLE (show T.hom ⁻¹ᵁ U ≤ ⊤ from le_top)).op).hom a) =
      (T.left.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom a := by
    exact (ConcreteCategory.congr_hom
      (T.left.presheaf.map_comp (homOfLE (show T.hom ⁻¹ᵁ U ≤ ⊤ from le_top)).op
        (homOfLE hW).op) a).symm
  rw [ec] at e
  exact e

end
end RationalCurves.JetAlgebra
