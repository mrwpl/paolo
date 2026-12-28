import RationalCurves.PullSquare

/-! Transport a quotient along a commutative square, retaining
the substitutions in the base rings on both sides. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.BaseSquare
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3200

variable {X Y C T : Scheme.{u}} (f : C ⟶ X) (j : T ⟶ C) (l : Y ⟶ X) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l) (M : X.Modules) {U : X.Opens} {A : C.Opens} {B : T.Opens}

include e in
theorem coefficients (a : A ≤ f ⁻¹ᵁ U) (b : B ≤ j ⁻¹ᵁ A) (c : B ≤ g ⁻¹ᵁ l ⁻¹ᵁ U) :
    (g.appLE (l ⁻¹ᵁ U) B c).hom.comp (l.appLE U _ le_rfl).hom =
    (j.appLE A B b).hom.comp (f.appLE U A a).hom := by
  have h : l.appLE U _ le_rfl ≫ g.appLE (l ⁻¹ᵁ U) B c = f.appLE U A a ≫ j.appLE A B b := by
    rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
    have aux (u v : T ⟶ X) (he : u = v) (p : B ≤ u ⁻¹ᵁ U) (q : B ≤ v ⁻¹ᵁ U) :
        u.appLE U B p = v.appLE U B q := by subst v; rfl
    exact aux _ _ e.symm _ _
  exact congrArg CommRingCat.Hom.hom h

variable {D : Y.Modules} (φ : (Scheme.Modules.pullback l).obj M ⟶ D)

def transported : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback f).obj M) ⟶
    (Scheme.Modules.pullback g).obj D :=
  (carry f j l g e M).hom ≫ (Scheme.Modules.pullback g).map φ

theorem transported_on (a : A ≤ f ⁻¹ᵁ U) (b : B ≤ j ⁻¹ᵁ A)
    (c : B ≤ g ⁻¹ᵁ l ⁻¹ᵁ U) (v : Γ(M,U)) :
    (transported f j l g e M φ).app B
        (pullbackSectionsOn j _ A B b (pullbackSectionsOn f M U A a v)) =
      pullbackSectionsOn g D (l ⁻¹ᵁ U) B c (φ.app _ (Tangent.along l M U v)) := by
  unfold transported
  rw [Hom.comp_app,ConcreteCategory.comp_apply,carry_on f j l g e M a b c]
  exact Tangent.pull_map g φ _ _

end
end RationalCurves.BaseSquare
