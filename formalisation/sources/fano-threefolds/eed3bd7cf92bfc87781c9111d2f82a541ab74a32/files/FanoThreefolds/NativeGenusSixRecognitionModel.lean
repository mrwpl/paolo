import FanoThreefolds.NativeGenusSixConstructionTarget
import FanoThreefolds.NativeGenusSixConstructionVertexPoint
import FanoThreefolds.NativeGenusBoundModel
import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The three hyperplanes cut out the whole seven-plane over k, with its
ordinary hyperplane bundle induced from the ambient projective space. -/
def LinearSevenPlane (b : AlgebraicGeometry.Proj (polyGrading k 7) ⟶
    AlgebraicGeometry.Proj (polyGrading k 10)) (L : Fin 3 → polyGrading k 10 1) : Prop :=
  IsClosedImmersion b ∧ b ≫ projToSpecCoeff k 10 = projToSpecCoeff k 7 ∧
  b.ker = GenusSix.linearIdeal L ∧
  Nonempty (PanelG.RegularCut.cutTwist b 1 ≅ twistingSheaf (polyGrading k 7) 1)

/-- Ambient linear sections restrict onto the complete system on X.
The three rows span the full kernel on linear forms. -/
def LinearRestriction (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (L : Fin 3 → polyGrading k 10 1) : Prop :=
  Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 10) 1)) ∧
  ∀ T : polyGrading k 10 1,
    pullbackSectionTop j (twistingSheaf (polyGrading k 10) 1)
      (degreeSection (polyGrading k 10) 1 T) = 0 ↔ T ∈ Submodule.span k (Set.range L)

/-- In the ordinary case the seven-plane misses the vertex. In the special
case it contains the vertex and the quadric is nonzero there. -/
def VertexPosition (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) : Prop :=
  ((∃ a : Fin 3, (L a).val.coeff (Finsupp.single 0 1) ≠ 0) ∧
    GenusSix.Vertex.point k ∉ (GenusSix.linearIdeal L).support) ∨
  ((∀ a : Fin 3, (L a).val.coeff (Finsupp.single 0 1) = 0) ∧
    GenusSix.Vertex.point k ∈ (GenusSix.linearIdeal L).support ∧
    F.val.coeff (Finsupp.single 0 2) ≠ 0)

/-- The complete anticanonical embedding of the given threefold identifies
it over k with the entire Gushel–Mukai intersection. The ambient quadric
restricts to the quadratic section on the literal seven-plane. -/
def Presentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 7))
    (b : AlgebraicGeometry.Proj (polyGrading k 7) ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2),
    let q := GenusSix.restrictQuadric L F
    IsClosedImmersion i ∧ LowGenus.CompletePolarization s i ∧
    LinearIndependent k L ∧ LinearSevenPlane b L ∧ i ≫ b = j ∧
    IsClosedImmersion j ∧ j ≫ projToSpecCoeff k 10 = s ∧
    j.ker = GenusSix.sectionIdeal L q ∧
    j.ker = GenusSix.coneIdeal k ⊔ (b.ker ⊔ PanelG.RegularCut.equationIdeal F) ∧
    GenusSix.Vertex.point k ∉ Set.range j ∧ VertexPosition L F ∧
    GenusSix.SuppliedIdentification s j L q ∧
    Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ sheafDual (canonicalBundle s)) ∧
    LinearRestriction j L

end FanoThreefolds.PanelE.GenusSixRecognition
