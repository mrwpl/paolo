import Negativity.DegreeEulerFiniteStalkSum
import Negativity.DegreeEulerResidueWeight

/-!
The finite-scheme global-section dimension as a weighted sum using the
actual residue degrees of its structure morphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finrank_globalSections_eq_finsum_length_mul_residueDegree
    {k : Type u} [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsFinite g] :
    letI : Algebra k Γ(Z, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(Z, ⊤) =
      ∑ᶠ z : Z,
        (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat *
          g.residueDegree z := by
  letI : Algebra k Γ(Z, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  rw [finrank_globalSections_eq_finsum_weighted_stalk_length g]
  apply finsum_congr
  intro z
  exact congrArg
    (fun d : ℕ =>
      (Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat * d)
    (finiteScheme_stalkResidueFinrank_eq_residueDegree g z)

end Negativity
