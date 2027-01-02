import RationalCurves.JetAlgebra.TotalSpaceScaleFunctions
import MiyaokaMori.Paper.S2WeightedJets.Jets.RelativeJetScheme

/-! Generic scalar formula for linear functions restricted to an actual
homogeneous cone. Kept independent of the choice of projective embedding. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (CommRingCat.of K))]
  (A : C.Modules) [A.IsLineBundle] (N : ℕ) {ι : Type u}
  (deg : ι → ℕ) (F : ι → MvPolynomial (Fin (N+1)) K) (hF : ∀ i, (F i).IsHomogeneous (deg i))

def coneLinearFunction (U : C.Opens) (ξ : Γ(dual (Scheme.Modules.pow A (N+1)),U)) :
    Γ((twistedAffineCone A N deg F hF).left, (twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U) :=
  ((twistedAffineCone.ι A N deg F hF).appLE
    ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U)
    ((twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U) le_rfl).hom
      (Scheme.totalSpace.linearFunction (Scheme.Modules.pow A (N+1)) U ξ)

theorem cone_scale_lands {W : Scheme.{u}} (v : Γ(W,⊤)ˣ)
    (g : W ⟶ (twistedAffineCone A N deg F hF).left) (U : C.Opens) (B : W.Opens)
    (hB : B ≤ g ⁻¹ᵁ ((twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U)) :
    B ≤ twistedAffineCone.scale A N deg F hF v g ⁻¹ᵁ
      ((twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, twistedAffineCone.scale_comp_hom, Scheme.Hom.comp_preimage]
  exact hB

theorem cone_inclusion_preimage {W : Scheme.{u}}
    (g : W ⟶ (twistedAffineCone A N deg F hF).left) (U : C.Opens) :
    (g ≫ twistedAffineCone.ι A N deg F hF) ⁻¹ᵁ
        ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) =
      g ⁻¹ᵁ ((twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, Category.assoc]
  rfl

theorem cone_scale_linearFunction {W : Scheme.{u}} (v : Γ(W,⊤)ˣ)
    (g : W ⟶ (twistedAffineCone A N deg F hF).left) (U : C.Opens) (B : W.Opens)
    (hB : B ≤ g ⁻¹ᵁ ((twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U))
    (ξ : Γ(dual (Scheme.Modules.pow A (N+1)),U)) :
    ((twistedAffineCone.scale A N deg F hF v g).appLE
        ((twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U) B
        (cone_scale_lands A N deg F hF v g U B hB)).hom (coneLinearFunction A N deg F hF U ξ) =
      (W.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom (v : Γ(W,⊤)) *
        (g.appLE ((twistedAffineCone A N deg F hF).hom ⁻¹ᵁ U) B hB).hom
          (coneLinearFunction A N deg F hF U ξ) := by
  let π := (twistedAffineCone A N deg F hF).hom
  let i := twistedAffineCone.ι A N deg F hF
  let T := Over.mk (g ≫ π)
  let m : T ⟶ Scheme.totalSpace (Scheme.Modules.pow A (N+1)) :=
    Over.homMk (g ≫ i) (Category.assoc _ _ _)
  let χ := Scheme.totalSpace.linearFunction (Scheme.Modules.pow A (N+1)) U ξ
  have hT : B ≤ T.hom ⁻¹ᵁ U := by
    change B ≤ (g ≫ π) ⁻¹ᵁ U
    rwa [Scheme.Hom.comp_preimage]
  have e := totalSpace_smul_linearFunctionOn (Scheme.Modules.pow A (N+1)) T m (v : Γ(W,⊤)) U ξ B hT
  have hb0 : B ≤ (g ≫ i) ⁻¹ᵁ ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) := by
    rw [cone_inclusion_preimage]
    exact hB
  have hbs : B ≤ (twistedAffineCone.scale A N deg F hF v g ≫ i) ⁻¹ᵁ
      ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) := by
    rw [cone_inclusion_preimage]
    exact cone_scale_lands A N deg F hF v g U B hB
  have comp (h : W ⟶ (twistedAffineCone A N deg F hF).left) (hh : B ≤ h ⁻¹ᵁ (π ⁻¹ᵁ U))
      (hhi : B ≤ (h ≫ i) ⁻¹ᵁ ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U)) :
      (h.appLE (π ⁻¹ᵁ U) B hh).hom (coneLinearFunction A N deg F hF U ξ) =
        ((h ≫ i).appLE ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) B hhi).hom χ :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE h i _ (π ⁻¹ᵁ U) B le_rfl hh) χ
  calc
    _ = ((twistedAffineCone.scale A N deg F hF v g ≫ i).appLE
        ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) B hbs).hom χ :=
      comp _ (cone_scale_lands A N deg F hF v g U B hB) hbs
    _ = (W.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom (v : Γ(W,⊤)) *
        ((g ≫ i).appLE ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) B hb0).hom χ := by
      let m' := (Scheme.totalSpaceHomEquiv (Scheme.Modules.pow A (N+1)) T).symm
        ((v : Γ(W,⊤)) • Scheme.totalSpaceHomEquiv (Scheme.Modules.pow A (N+1)) T m)
      have hm : twistedAffineCone.scale A N deg F hF v g ≫ i = m'.left :=
        twistedAffineCone.scale_comp_ι A N deg F hF v g
      have hb : B ≤ m'.left ⁻¹ᵁ ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) :=
        hT.trans (Scheme.totalSpace.preimage_le_of_over _ T m' U)
      have eh := Scheme.Hom.appLE_congr_hom hm
        ((Scheme.totalSpace (Scheme.Modules.pow A (N+1))).hom ⁻¹ᵁ U) B
        hbs hb
      exact (ConcreteCategory.congr_hom eh χ).trans e
    _ = _ := congrArg (fun x =>
      (W.presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom (v : Γ(W,⊤)) * x) (comp g hB hb0).symm

end
end RationalCurves.JetAlgebra
