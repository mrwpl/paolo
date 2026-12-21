import FanoThreefolds.NativeGenusTenConstructionTarget
import FanoThreefolds.NativeGenusBoundModel
import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusTenRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The two hyperplanes cut out the entire eleven-plane over the given field.
The embedding pulls the ambient hyperplane line back to the ordinary O(1). -/
def LinearElevenPlane (b : AlgebraicGeometry.Proj (polyGrading k 11) ⟶
    AlgebraicGeometry.Proj (polyGrading k 13)) (L : Fin 2 → polyGrading k 13 1) : Prop :=
  IsClosedImmersion b ∧ b ≫ projToSpecCoeff k 13 = projToSpecCoeff k 11 ∧
  b.ker = (⨆ i : Fin 2, PanelG.RegularCut.equationIdeal (L i)) ∧
  Nonempty (PanelG.RegularCut.cutTwist b 1 ≅ twistingSheaf (polyGrading k 11) 1)

/-- Restriction of ambient linear forms gives the complete system on X.
Its kernel is exactly the span of the two defining forms. -/
def LinearRestriction (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (L : Fin 2 → polyGrading k 13 1) : Prop :=
  Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 13) 1)) ∧
  ∀ F : polyGrading k 13 1,
    pullbackSectionTop j (twistingSheaf (polyGrading k 13) 1)
      (degreeSection (polyGrading k 13) 1 F) = 0 ↔ F ∈ Submodule.span k (Set.range L)

/-- The complete anticanonical embedding of X followed by a linear embedding
has the full ideal of a linear section of the split adjoint G₂ variety. -/
def Presentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 11))
    (b : AlgebraicGeometry.Proj (polyGrading k 11) ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (L : Fin 2 → polyGrading k 13 1),
    IsClosedImmersion i ∧ LowGenus.CompletePolarization s i ∧
    LinearIndependent k L ∧ LinearElevenPlane b L ∧ i ≫ b = j ∧
    IsClosedImmersion j ∧ j ≫ projToSpecCoeff k 13 = s ∧
    j.ker = GenusTen.sectionIdeal L ∧ j.ker = GenusTen.adjointIdeal k ⊔ b.ker ∧
    Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ sheafDual (canonicalBundle s)) ∧ LinearRestriction j L

end FanoThreefolds.PanelE.GenusTenRecognition
