import Negativity.FiniteMapDegreeSemanticResidueTower
import Mathlib.AlgebraicGeometry.ResidueField

/-! Residue degrees multiply under composition of scheme morphisms.
This is the geometric counterpart of the inertia-degree tower formula. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem scheme_residueDegree_comp
    {C B Z : Scheme.{u}} (f : C ⟶ B) (g : B ⟶ Z) (x : C) :
    g.residueDegree (f x) * f.residueDegree x =
      (f ≫ g).residueDegree x := by
  letI : Algebra (Z.residueField (g (f x))) (B.residueField (f x)) :=
    (g.residueFieldMap (f x)).hom.toAlgebra
  letI : Algebra (B.residueField (f x)) (C.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  letI : Algebra (Z.residueField (g (f x))) (C.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  haveI : IsScalarTower (Z.residueField (g (f x)))
      (B.residueField (f x)) (C.residueField x) := by
    apply IsScalarTower.of_algebraMap_eq'
    exact congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x)
  exact Module.finrank_mul_finrank
    (Z.residueField (g (f x))) (B.residueField (f x)) (C.residueField x)

end Negativity
