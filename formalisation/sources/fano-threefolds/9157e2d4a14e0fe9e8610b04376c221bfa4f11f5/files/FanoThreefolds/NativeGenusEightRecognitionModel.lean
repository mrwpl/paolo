import FanoThreefolds.APIGenusEightConstructionUnit06
import FanoThreefolds.NativeGenusBoundModel
import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open API20261208.GenusEight

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The nine-plane is the entire zero scheme of the five hyperplanes. Its
polarization comes from the ordinary hyperplane line of the ambient space. -/
def LinearNinePlane (b : AlgebraicGeometry.Proj (polyGrading k 9) ⟶
    AlgebraicGeometry.Proj (polyGrading k 14)) (L : Fin 5 → polyGrading k 14 1) : Prop :=
  IsClosedImmersion b ∧ b ≫ projToSpecCoeff k 14 = projToSpecCoeff k 9 ∧
  b.ker = (⨆ i, formIdeal k 1 (L i)) ∧
  Nonempty (sectionTwist b 1 ≅ twistingSheaf (polyGrading k 9) 1)

/-- All ambient linear sections restrict onto the complete linear system.
The kernel is exactly the span of the five defining forms. -/
def LinearRestriction (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14))
    (L : Fin 5 → polyGrading k 14 1) : Prop :=
  Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 14) 1)) ∧
  ∀ F : polyGrading k 14 1,
    pullbackSectionTop j (twistingSheaf (polyGrading k 14) 1)
      (degreeSection (polyGrading k 14) 1 F) = 0 ↔ F ∈ Submodule.span k (Set.range L)

/-- A presentation of the given threefold, with equalities of ideal sheaves both
in the fifteen Plücker equations and in the native Grassmannian immersion. -/
def Presentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9))
    (b : AlgebraicGeometry.Proj (polyGrading k 9) ⟶ AlgebraicGeometry.Proj (polyGrading k 14))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14))
    (L : Fin 5 → polyGrading k 14 1),
    IsClosedImmersion i ∧ LowGenus.CompletePolarization s i ∧
    LinearIndependent k L ∧ LinearNinePlane b L ∧ i ≫ b = j ∧
    IsClosedImmersion j ∧ j ≫ projToSpecCoeff k 14 = s ∧
    j.ker = sectionIdeal k L ∧ j.ker = (Frame.immersion k).ker ⊔ b.ker ∧
    Nonempty (sectionTwist j 1 ≅ sheafDual (canonicalBundle s)) ∧ LinearRestriction j L

end FanoThreefolds.PanelE.GenusEightRecognition
