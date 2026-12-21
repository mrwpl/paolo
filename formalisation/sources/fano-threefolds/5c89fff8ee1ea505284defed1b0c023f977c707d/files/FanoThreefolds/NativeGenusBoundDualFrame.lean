import FanoThreefolds.PanelEPointProjAtlasRestriction
import FanoThreefolds.PanelGRankOneTarget
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
noncomputable section

private theorem dual_generator_bijective (R M : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] (g : M) (gen : Function.Bijective fun a : R => a • g) :
    Function.Bijective fun d : Module.Dual R M => d g := by
  constructor
  · intro d e h
    change d g = e g at h
    apply LinearMap.ext
    intro z
    obtain ⟨a, rfl⟩ := gen.2 z
    exact (d.map_smul a g).trans ((congrArg (a • ·) h).trans (e.map_smul a g).symm)
  · intro r
    let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M g) gen
    have he : e.symm g = 1 := e.symm_apply_eq.mpr (one_smul _ _).symm
    refine ⟨r • e.symm.toLinearMap, ?_⟩
    change r * e.symm g = r
    rw [he, mul_one]

/-- Over an affine open, evaluation at a generator of the dual line
identifies sections of the original line with regular functions. -/
theorem evaluation_at_frame {X : Scheme.{u}} (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    [(dualSheaf L).IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U)
    (g : Γ(dualSheaf L,U)) (gen : Function.Bijective fun a : Γ(X,U) => a • g) :
    Function.Bijective fun z : Γ(L,U) => evalAt L g z := by
  have d : Function.Bijective ((toDoubleDual L).app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (isIso_toDoubleDual_of_isInvertible L) U)
  let e := affineDualByEvaluation (dualSheaf L) U hU
  have eq : (fun z : Γ(L,U) => evalAt L g z) =
      (fun f : Module.Dual Γ(X,U) Γ(dualSheaf L,U) => f g) ∘
        (e ∘ ((toDoubleDual L).app U)) :=
    funext fun z => (toDoubleDual_val_app_apply L U z g).symm
  rw [eq]
  exact (dual_generator_bijective Γ(X,U) Γ(dualSheaf L,U) g gen).comp (e.bijective.comp d)

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [v : IsProjectiveVariety k s] [Smooth s]

/-- The local anticanonical frame is a genuine basis of the dual
of the affine top differentials, so its evaluation is bijective. -/
theorem volume_frame (dim : topologicalKrullDim X = 3)
    (U : X.Opens) (hU : IsAffineOpen U)
    (g : Γ(sheafDual (canonicalBundle s),U))
    (gen : Function.Bijective fun a : Γ(X,U) => a • g) :
    Function.Bijective (actualDualCoordinates s U hU g) := by
  letI : MMP.Mori.IsVariety k s := v.toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (canonicalBundle s) := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (dualSheaf (canonicalBundle s)) := PanelG.threefoldAnticanonicalInvertible s dim
  letI : (dualSheaf (canonicalBundle s)).IsQuasicoherent :=
    AlgebraicGeometry.isQuasicoherent_of_isInvertible (dualSheaf (canonicalBundle s))
  have d := evaluation_at_frame (canonicalBundle s) U hU g gen
  exact d.comp (actualThreeForms s U hU).bijective

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
