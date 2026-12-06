import StacksFrontier.AlgebraicGeometry.RelativeProjQcohSheaf.AffineOpenTensorSections
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.AffineOpenTensorSections

universe u v

attribute [local instance] Stacks.Algebraization.sectionsModuleΓ
  Stacks.Algebraization.sectionsModuleΓSheaf Stacks.Algebraization.sectionsSMulCommClassΓ
  Stacks.Algebraization.sectionsModuleΓPresheaf Stacks.Algebraization.sectionsModuleΓSheafPresheaf
  Stacks.Algebraization.sectionsModuleΓSheafVal

namespace FanoThreefolds.PanelE

variable {X : Scheme.{u}} {Y : Scheme.{v}} {U : X.Opens} {V : Y.Opens}

/-- A mixed-universe change of chart for two sheaves induces one for their genuine
tensor product. The two tensor products of sections are over the local coordinate rings. -/
def smallAmple_chartTensor (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [Algebra Γ(X,U) Γ(Y,V)] (F G : X.Modules) (F' G' : Y.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] [F'.IsQuasicoherent] [G'.IsQuasicoherent]
    (e : Γ(Y,V) ⊗[Γ(X,U)] Γ(F,U) ≃ₗ[Γ(Y,V)] Γ(F',V))
    (f : Γ(Y,V) ⊗[Γ(X,U)] Γ(G,U) ≃ₗ[Γ(Y,V)] Γ(G',V)) :
    Γ(Y,V) ⊗[Γ(X,U)] Γ(tensorMod F G,U) ≃ₗ[Γ(Y,V)] Γ(tensorMod F' G',V) :=
  ((gammaTensorEquiv hU F G).symm.baseChange Γ(X,U) Γ(Y,V) _ _).trans
    ((AlgebraTensorModule.distribBaseChange Γ(X,U) Γ(Y,V) Γ(F,U) Γ(G,U)).trans
      ((TensorProduct.congr e f).trans (gammaTensorEquiv hV F' G')))

theorem smallAmple_chartTensor_tmul (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [Algebra Γ(X,U) Γ(Y,V)] (F G : X.Modules) (F' G' : Y.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] [F'.IsQuasicoherent] [G'.IsQuasicoherent]
    (e : Γ(Y,V) ⊗[Γ(X,U)] Γ(F,U) ≃ₗ[Γ(Y,V)] Γ(F',V))
    (f : Γ(Y,V) ⊗[Γ(X,U)] Γ(G,U) ≃ₗ[Γ(Y,V)] Γ(G',V))
    (r : Γ(Y,V)) (x : Γ(F,U)) (y : Γ(G,U)) :
    smallAmple_chartTensor hU hV F G F' G' e f (r ⊗ₜ[Γ(X,U)] gammaTmul F G U x y) =
      gammaTmul F' G' V (e (r ⊗ₜ[Γ(X,U)] x)) (f (1 ⊗ₜ[Γ(X,U)] y)) := by
  have inner : (gammaTensorEquiv hU F G).symm (gammaTmul F G U x y) = x ⊗ₜ[Γ(X,U)] y :=
    (congrArg (gammaTensorEquiv hU F G).symm (gammaTensorEquiv_tmul hU F G x y).symm).trans
      ((gammaTensorEquiv hU F G).symm_apply_apply _)
  simp only [smallAmple_chartTensor, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    inner, AlgebraTensorModule.distribBaseChange_tmul,
    TensorProduct.congr_tmul, gammaTensorEquiv_tmul]

private theorem smallAmple_resTmul {U₁ : X.Opens} (h : U₁ ≤ U) (F G : X.Modules)
    (x : Γ(F,U)) (y : Γ(G,U)) :
    (tensorMod F G).val.map (homOfLE h).op (gammaTmul F G U x y) =
      gammaTmul F G U₁ (F.val.map (homOfLE h).op x) (G.val.map (homOfLE h).op y) :=
  Stacks.AlgebraicGeometry.RestrictionSections.tensorSheafUnit_val_map
    (ofScheme F) (ofScheme G) (homOfLE h).op x y

/-- Restriction compatibility for every section of the tensor sheaf follows from the
two factor comparisons. A tensor section on an affine overlap need not be a pure tensor. -/
theorem smallAmple_chartTensor_restrict {U₁ : X.Opens} {V₁ : Y.Opens}
    (hU : IsAffineOpen U) (hU₁ : IsAffineOpen U₁) (hV : IsAffineOpen V) (hV₁ : IsAffineOpen V₁)
    (h : U₁ ≤ U) (h' : V₁ ≤ V)
    [Algebra Γ(X,U) Γ(Y,V)] [Algebra Γ(X,U₁) Γ(Y,V₁)]
    (F G : X.Modules) (F' G' : Y.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent] [F'.IsQuasicoherent] [G'.IsQuasicoherent]
    (e : Γ(Y,V) ⊗[Γ(X,U)] Γ(F,U) ≃ₗ[Γ(Y,V)] Γ(F',V))
    (f : Γ(Y,V) ⊗[Γ(X,U)] Γ(G,U) ≃ₗ[Γ(Y,V)] Γ(G',V))
    (e₁ : Γ(Y,V₁) ⊗[Γ(X,U₁)] Γ(F,U₁) ≃ₗ[Γ(Y,V₁)] Γ(F',V₁))
    (f₁ : Γ(Y,V₁) ⊗[Γ(X,U₁)] Γ(G,U₁) ≃ₗ[Γ(Y,V₁)] Γ(G',V₁))
    (he : ∀ a : Γ(F,U), e₁ (1 ⊗ₜ[Γ(X,U₁)] (F.val.map (homOfLE h).op a)) =
      F'.val.map (homOfLE h').op (e (1 ⊗ₜ[Γ(X,U)] a)))
    (hf : ∀ b : Γ(G,U), f₁ (1 ⊗ₜ[Γ(X,U₁)] (G.val.map (homOfLE h).op b)) =
      G'.val.map (homOfLE h').op (f (1 ⊗ₜ[Γ(X,U)] b)))
    (x : Γ(tensorMod F G,U)) :
    smallAmple_chartTensor hU₁ hV₁ F G F' G' e₁ f₁
        (1 ⊗ₜ[Γ(X,U₁)] (tensorMod F G).val.map (homOfLE h).op x) =
      (tensorMod F' G').val.map (homOfLE h').op
        (smallAmple_chartTensor hU hV F G F' G' e f (1 ⊗ₜ[Γ(X,U)] x)) := by
  let res : Γ(tensorMod F G,U) →+ Γ(tensorMod F G,U₁) :=
    ((tensorMod F G).presheaf.map (homOfLE h).op).hom
  let res' : Γ(tensorMod F' G',V) →+ Γ(tensorMod F' G',V₁) :=
    ((tensorMod F' G').presheaf.map (homOfLE h').op).hom
  change smallAmple_chartTensor hU₁ hV₁ F G F' G' e₁ f₁ (1 ⊗ₜ[Γ(X,U₁)] res x) =
    res' (smallAmple_chartTensor hU hV F G F' G' e f (1 ⊗ₜ[Γ(X,U)] x))
  obtain ⟨z,rfl⟩ := (gammaTensorEquiv hU F G).surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul a b =>
    let a₁ := F.val.map (homOfLE h).op a
    let b₁ := G.val.map (homOfLE h).op b
    let a' := e (1 ⊗ₜ[Γ(X,U)] a)
    let b' := f (1 ⊗ₜ[Γ(X,U)] b)
    rw [gammaTensorEquiv_tmul hU F G a b]
    calc
      _ = smallAmple_chartTensor hU₁ hV₁ F G F' G' e₁ f₁
          (1 ⊗ₜ[Γ(X,U₁)] gammaTmul F G U₁ a₁ b₁) :=
        congrArg (fun w : Γ(tensorMod F G,U₁) =>
          smallAmple_chartTensor hU₁ hV₁ F G F' G' e₁ f₁ (1 ⊗ₜ[Γ(X,U₁)] w))
          (smallAmple_resTmul h F G a b)
      _ = gammaTmul F' G' V₁ (e₁ (1 ⊗ₜ[Γ(X,U₁)] a₁)) (f₁ (1 ⊗ₜ[Γ(X,U₁)] b₁)) :=
        smallAmple_chartTensor_tmul hU₁ hV₁ F G F' G' e₁ f₁ 1 a₁ b₁
      _ = gammaTmul F' G' V₁ (F'.val.map (homOfLE h').op a') (G'.val.map (homOfLE h').op b') :=
        congrArg₂ (gammaTmul F' G' V₁) (he a) (hf b)
      _ = res' (gammaTmul F' G' V a' b') := (smallAmple_resTmul h' F' G' a' b').symm
      _ = _ := congrArg res' (smallAmple_chartTensor_tmul hU hV F G F' G' e f 1 a b).symm

end FanoThreefolds.PanelE
