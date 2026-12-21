import FanoThreefolds.NativeGenusTenConstructionTarget

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusTen.Existence
noncomputable section

/-- Coefficients of two ordered forms on the fourteen adjoint coordinates. -/
abbrev Index := Fin 2 × Fin 14

abbrev Space (k : Type u) [CommRing k] : Scheme.{u} :=
  Spec (.of (MvPolynomial Index k))

variable {K : Type u} [Field K]

/-- The point of the actual affine coefficient scheme classified by the tuple. -/
def coefficientPoint (k : Type u) [Field k] [Algebra k K] (a : Index → K) :
    Spec (.of K) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) a))

/-- Ordered hyperplane equations in the homogeneous coordinates of the split model. -/
def rows (a : Index → K) : Fin 2 → polyGrading K 13 1 :=
  fun i => ⟨∑ j : Fin 14, C (a (i,j)) * X j,
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j⟩

/-- The actual closed section with its given embedding and restricted polarization. -/
def FibreConclusion (L : Fin 2 → polyGrading K 13 1) : Prop :=
  let I := sectionIdeal L
  let j := I.subschemeι
  let s := j ≫ projToSpecCoeff K 13
  LinearIndependent K L ∧ Nonempty I.subscheme ∧ topologicalKrullDim I.subscheme = 3 ∧
    SmoothOfRelativeDimension 3 s ∧ SuppliedIdentification s j L ∧ ModelConclusion s j

end
end FanoThreefolds.PanelE.GenusTen.Existence
