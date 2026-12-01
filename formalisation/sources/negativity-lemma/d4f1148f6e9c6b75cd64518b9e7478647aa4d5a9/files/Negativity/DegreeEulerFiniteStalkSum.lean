import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks

/-!
A finite scheme over a field has global-section dimension equal to its
ground-field weighted sum of Artinian local lengths. This is the finite
algebra step between Euler degree and the project's local order formula.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finrank_globalSections_eq_finsum_weighted_stalk_length
    {k : Type u} [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsFinite g] :
    letI : Algebra k Γ(Z, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(Z, ⊤) =
      ∑ᶠ z : Z,
        letI : Algebra k (Z.presheaf.stalk z) :=
          ((Z.presheaf.germ ⊤ z (by simp)).hom.comp
            ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toAlgebra
        (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat *
          Module.finrank k (IsLocalRing.ResidueField (Z.presheaf.stalk z)) := by
  letI : Algebra k Γ(Z, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  calc
    Module.finrank k Γ(Z, ⊤) =
        ∑ᶠ z : Z,
          letI : Algebra k (Z.presheaf.stalk z) :=
            ((Z.presheaf.germ ⊤ z (by simp)).hom.comp
              ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toAlgebra
          Module.finrank k (Z.presheaf.stalk z) :=
      finrank_globalSections_eq_finsum_finrank_stalk k g
    _ = _ := by
      apply finsum_congr
      intro z
      exact finrank_stalk_eq_length_mul_finrank_residueField k g z

end Negativity
