import RationalCurves.TwistedEquations
import MiyaokaMori.AlgebraicGeometry.Divisors.Cartier.CartierDominantPullback

/-! Original ground-field constants in an actual function field.
The categorical structure-map presentation agrees with affine section
constants, and dominant original-field morphisms preserve these constants. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local instance topNonempty (Y : Scheme.{u}) [IsIntegral Y] : Nonempty (⊤ : Y.Opens) :=
  ⟨⟨genericPoint Y,trivial⟩⟩

theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ (by intro x hx; trivial) = f.appTop := by
  exact f.appLE_eq_app (U := ⊤)

def functionFieldConstants (K : Type u) [Field K] (Y : Scheme.{u})
    [Y.Over (Spec (CommRingCat.of K))] [IsIntegral Y] : K →+* Y.functionField :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    (Y ↘ Spec (CommRingCat.of K)).appTop ≫ Y.germToFunctionField ⊤).hom

theorem functionFieldConstants_eq_germ {K : Type u} [Field K] (Y : Scheme.{u})
    [Y.Over (Spec (CommRingCat.of K))] [IsIntegral Y] :
    functionFieldConstants K Y = (Y.germToFunctionField ⊤).hom.comp (Cone.fieldOn K (⊤ : Y.Opens)) := by
  dsimp only [functionFieldConstants,Cone.fieldOn]
  rw [appLE_top_eq_appTop]
  rfl

theorem functionFieldConstants_spec {K : Type u} [Field K] {R : CommRingCat.{u}} [IsDomain R]
    (ρ : K →+* R) :
    letI : (Spec R).Over (Spec (CommRingCat.of K)) := ⟨Spec.map (CommRingCat.ofHom ρ)⟩
    functionFieldConstants K (Spec R) = (algebraMap R (Spec R).functionField).comp ρ := by
  letI : (Spec R).Over (Spec (CommRingCat.of K)) := ⟨Spec.map (CommRingCat.ofHom ρ)⟩
  apply RingHom.ext
  intro a
  change (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (Spec.map (CommRingCat.ofHom ρ)).appTop) ≫
    (Spec R).germToFunctionField ⊤).hom a = _
  rw [← Scheme.ΓSpecIso_inv_naturality,Category.assoc,Scheme.ΓSpecIso_inv]
  rfl

theorem dominantFunctionFieldMap_constants {K : Type u} [Field K] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [Y.Over (Spec (CommRingCat.of K))]
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (hf : f ≫ (Y ↘ Spec (CommRingCat.of K)) = X ↘ Spec (CommRingCat.of K)) :
    (Scheme.dominantFunctionFieldMap f).hom.comp (functionFieldConstants K Y) =
      functionFieldConstants K X := by
  letI : Nonempty (f ⁻¹ᵁ (⊤ : Y.Opens)) := ⟨⟨genericPoint X,trivial⟩⟩
  rw [functionFieldConstants_eq_germ,functionFieldConstants_eq_germ]
  apply RingHom.ext
  intro a
  change Scheme.dominantFunctionFieldMap f (Y.germToFunctionField ⊤ (Cone.fieldOn K ⊤ a)) =
    X.germToFunctionField ⊤ (Cone.fieldOn K ⊤ a)
  rw [dominantFunctionFieldMap_germToFunctionField]
  have hs : (f.app ⊤).hom.comp (Cone.fieldOn K (⊤ : Y.Opens)) = Cone.fieldOn K (⊤ : X.Opens) := by
    have hs := Cone.scalar_pull (K := K) (g := f) (U := (⊤ : Y.Opens))
      (V := (⊤ : X.Opens)) hf (by intro x hx; trivial)
    rw [appLE_top_eq_appTop] at hs
    exact hs
  exact congrArg (X.germToFunctionField ⊤) (DFunLike.congr_fun hs a)

end
end RationalCurves.JetAlgebra
