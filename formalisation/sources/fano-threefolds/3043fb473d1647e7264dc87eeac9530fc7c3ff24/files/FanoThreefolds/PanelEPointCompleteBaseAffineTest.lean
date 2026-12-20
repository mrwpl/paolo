import FanoThreefolds.IntrinsicFixedDivisors
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.ZeroSchemeIdeal
import Mathlib.LinearAlgebra.Dual.Lemmas

open CategoryTheory AlgebraicGeometry Opposite
namespace FanoThreefolds.PanelE.PointProjAtlas

universe u

attribute [local instance] recognitionDivisorInvertible

/-- Every section of the complete system and every linear functional on its actual
restriction contribute the defining generators of the complete base ideal on an
arbitrary affine open. No choice of a frame on the open is needed. -/
theorem completeBase_affine_le_iff {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (U : X.affineOpens) (J : Ideal Γ(X,U.1)) :
    (fixedCompleteBaseIdeal L).ideal U ≤ J ↔
      ∀ (s : Γ(L,⊤)) (f : Module.Dual Γ(X,U.1) Γ(L,U.1)),
        f (L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s) ∈ J := by
  change (⨆ s : Γ(L,⊤), zeroScheme X L s).ideal U ≤ J ↔ _
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, iSup_le_iff]
  refine forall_congr' fun s => ?_
  rw [AlgebraicGeometry.zeroScheme_ideal,Ideal.span_le]
  constructor
  · intro values f
    exact values ⟨f,rfl⟩
  · rintro values a ⟨f,rfl⟩
    exact values f

/-- On a reflexive module all linear functionals on its dual are evaluations. -/
theorem dual_values_mem_iff {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] [Module.IsReflexive R V]
    (e : M ≃ₗ[R] Module.Dual R V) (x : M) (J : Ideal R) :
    (∀ f : Module.Dual R M, f x ∈ J) ↔ ∀ w : V, e x w ∈ J := by
  constructor
  · intro h w
    exact h ((Module.Dual.eval R V w).comp e.toLinearMap)
  · intro h f
    let g : Module.Dual R (Module.Dual R V) := f.comp e.symm.toLinearMap
    have hv : e x ((Module.evalEquiv R V).symm g) = f x :=
      (Module.apply_evalEquiv_symm_apply R V (e x) g).trans (congrArg f (e.symm_apply_apply x))
    exact hv ▸ h _

end FanoThreefolds.PanelE.PointProjAtlas
