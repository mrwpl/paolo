import FanoThreefolds.NativeGenusNineConstructionTarget
import FanoThreefolds.NativeGenusBoundModel
import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The three hyperplanes cut out the entire ten-plane over the given field.
The embedding pulls the ambient hyperplane line back to the ordinary O(1). -/
def LinearTenPlane (b : AlgebraicGeometry.Proj (polyGrading k 10) ⟶
    AlgebraicGeometry.Proj (polyGrading k 13)) (L : Fin 3 → polyGrading k 13 1) : Prop :=
  IsClosedImmersion b ∧ b ≫ projToSpecCoeff k 13 = projToSpecCoeff k 10 ∧
  b.ker = (⨆ i : Fin 3, GenusNine.hyperplaneIdeal k (L i)) ∧
  Nonempty (GenusNine.sectionTwist b 1 ≅ twistingSheaf (polyGrading k 10) 1)

/-- Restriction of ambient linear forms gives the complete system on X.
Its kernel is exactly the span of the three defining forms. -/
def LinearRestriction (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (L : Fin 3 → polyGrading k 13 1) : Prop :=
  Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 13) 1)) ∧
  ∀ F : polyGrading k 13 1,
    pullbackSectionTop j (twistingSheaf (polyGrading k 13) 1)
      (degreeSection (polyGrading k 13) 1 F) = 0 ↔ F ∈ Submodule.span k (Set.range L)

/-- The complete anticanonical embedding of X followed by a linear embedding
has the full ideal of a section of the primitive Plücker Lagrangian Grassmannian. -/
def Presentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (b : AlgebraicGeometry.Proj (polyGrading k 10) ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (L : Fin 3 → polyGrading k 13 1),
    IsClosedImmersion i ∧ LowGenus.CompletePolarization s i ∧
    LinearIndependent k L ∧ LinearTenPlane b L ∧ i ≫ b = j ∧
    IsClosedImmersion j ∧ j ≫ projToSpecCoeff k 13 = s ∧
    j.ker = GenusNine.sectionIdeal k L ∧ j.ker = GenusNine.lagrangianIdeal k ⊔ b.ker ∧
    Nonempty (GenusNine.sectionTwist j 1 ≅ sheafDual (canonicalBundle s)) ∧ LinearRestriction j L

end FanoThreefolds.PanelE.GenusNineRecognition
