import Negativity.DegreeSemanticResidueSurjective
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
A scheme map that is surjective on the relevant local ring has residue
degree one there. In particular this applies to a closed subscheme immersion.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem scheme_residueDegree_one_of_stalkMap_surjective
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (h : Function.Surjective (f.stalkMap x).hom) :
    f.residueDegree x = 1 := by
  letI : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  unfold Scheme.Hom.residueDegree
  exact Module.finrank_of_bijective_algebraMap
    (residueFieldMap_bijective_of_surjective (f.stalkMap x).hom h)

theorem subschemeι_residueDegree_one
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (z : I.subscheme) :
    I.subschemeι.residueDegree z = 1 :=
  scheme_residueDegree_one_of_stalkMap_surjective I.subschemeι z
    (I.subschemeι.stalkMap_surjective z)

end Negativity
