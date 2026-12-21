import FanoThreefolds.NativeGenusSevenConstructionTarget
import FanoThreefolds.NativeGenusBoundModel
import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Seven hyperplanes cut out the entire eight-plane over the original field.
Its embedding pulls the ambient hyperplane bundle back to O(1). -/
def LinearEightPlane (b : AlgebraicGeometry.Proj (polyGrading k 8) ⟶
    AlgebraicGeometry.Proj (polyGrading k 15)) (L : Fin 7 → polyGrading k 15 1) : Prop :=
  IsClosedImmersion b ∧ b ≫ projToSpecCoeff k 15 = projToSpecCoeff k 8 ∧
  b.ker = (⨆ i : Fin 7, PanelG.RegularCut.equationIdeal (L i)) ∧
  Nonempty (PanelG.RegularCut.cutTwist b 1 ≅ twistingSheaf (polyGrading k 8) 1)

/-- The ambient sections restrict onto the complete system on X.
The kernel on linear forms is exactly the span of the seven equations. -/
def LinearRestriction (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 15))
    (L : Fin 7 → polyGrading k 15 1) : Prop :=
  Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 15) 1)) ∧
  ∀ F : polyGrading k 15 1,
    pullbackSectionTop j (twistingSheaf (polyGrading k 15) 1)
      (degreeSection (polyGrading k 15) 1 F) = 0 ↔ F ∈ Submodule.span k (Set.range L)

/-- The complete anticanonical embedding followed by a linear embedding has
the full ideal of a codimension-seven section of the split spinor tenfold. -/
def Presentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 8))
    (b : AlgebraicGeometry.Proj (polyGrading k 8) ⟶ AlgebraicGeometry.Proj (polyGrading k 15))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 15))
    (L : Fin 7 → polyGrading k 15 1),
    IsClosedImmersion i ∧ LowGenus.CompletePolarization s i ∧
    LinearIndependent k L ∧ LinearEightPlane b L ∧ i ≫ b = j ∧
    IsClosedImmersion j ∧ j ≫ projToSpecCoeff k 15 = s ∧
    j.ker = GenusSeven.sectionIdeal L ∧ j.ker = GenusSeven.spinorIdeal k ⊔ b.ker ∧
    Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ sheafDual (canonicalBundle s)) ∧ LinearRestriction j L

end FanoThreefolds.PanelE.GenusSevenRecognition
