import Mathlib.AlgebraicGeometry.AffineScheme

open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal

/-- A ring map from the functions of an affine open into the global
functions of any test scheme is realized by an actual morphism into the
given scheme. Its image lies in that open and its restriction is the given map. -/
theorem affine_evaluation {X T : Scheme.{u}} (U : X.Opens) (hu : IsAffineOpen U)
    (φ : Γ(X,U) ⟶ Γ(T,⊤)) :
    ∃ (g : T ⟶ X) (h : ⊤ ≤ g ⁻¹ᵁ U), g.appLE U ⊤ h = φ := by
  let a := (ΓSpec.adjunction.homEquiv T (op Γ(X,U))) φ.op
  have h : ⊤ ≤ hu.fromSpec ⁻¹ᵁ U := hu.fromSpec_preimage_self.ge
  have ht : ⊤ ≤ a ⁻¹ᵁ (⊤ : (Spec Γ(X,U)).Opens) := by simp
  have inside : ⊤ ≤ (a ≫ hu.fromSpec) ⁻¹ᵁ U := fun x _ =>
    h (show a x ∈ (⊤ : (Spec Γ(X,U)).Opens) from trivial)
  have first : hu.fromSpec.appLE U ⊤ h = (Scheme.ΓSpecIso Γ(X,U)).inv := by
    have idOnTop : (eqToHom hu.fromSpec_preimage_self).op ≫ (homOfLE h).op =
        𝟙 (op (⊤ : (Spec Γ(X,U)).Opens)) := Subsingleton.elim _ _
    rw [Scheme.Hom.appLE,IsAffineOpen.fromSpec_app_self,Category.assoc,←Functor.map_comp,idOnTop,
      (Spec Γ(X,U)).presheaf.map_id (op (⊤ : (Spec Γ(X,U)).Opens)),Category.comp_id]
  have onTop : a.appLE ⊤ ⊤ ht = a.appTop := a.appLE_eq_app (U := ⊤)
  refine ⟨a ≫ hu.fromSpec,inside,?_⟩
  calc
    (a ≫ hu.fromSpec).appLE U ⊤ inside = hu.fromSpec.appLE U ⊤ h ≫ a.appLE ⊤ ⊤ ht :=
      (Scheme.Hom.appLE_comp_appLE a hu.fromSpec U ⊤ ⊤ h ht).symm
    _ = (Scheme.ΓSpecIso Γ(X,U)).inv ≫ a.appTop := congrArg₂ (· ≫ ·) first onTop
    _ = φ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
