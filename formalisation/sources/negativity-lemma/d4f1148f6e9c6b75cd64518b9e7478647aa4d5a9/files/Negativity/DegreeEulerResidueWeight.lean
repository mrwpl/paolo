import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks

/-!
The residue-field factor in the finite-scheme stalk formula is the actual
residue degree of its structure morphism to the ground field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finiteScheme_stalkResidueFinrank_eq_residueDegree
    {k : Type u} [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) (z : Z) :
    letI : Algebra k (Z.presheaf.stalk z) :=
      ((Z.presheaf.germ ⊤ z (by simp)).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toAlgebra
    Module.finrank k (IsLocalRing.ResidueField (Z.presheaf.stalk z)) =
      g.residueDegree z := by
  letI : Algebra k (Z.presheaf.stalk z) :=
    ((Z.presheaf.germ ⊤ z (by simp)).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom).toAlgebra
  exact (g.residueDegree_eq_finrank z).symm

end Negativity
