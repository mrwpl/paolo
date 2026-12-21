import FanoThreefolds.NativeGenusTwelveConstructionTarget
import FanoThreefolds.NativeGenusBoundModel
import FanoThreefolds.LowGenusTargets

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open GenusTwelve (orderedDimension)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The native Plücker immersion has one coordinate for each ordered triple. -/
noncomputable def orderedVariable (k : Type u) [Field k] (q : Fin 3 ↪ Fin 7) :
    polyGrading k orderedDimension 1 :=
  ⟨MvPolynomial.X (Grassmannian.pluckerIndexEquiv 4 7 q), MvPolynomial.isHomogeneous_X k _⟩

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Adjacent transpositions impose alternation. In the resulting exterior
power the three contractions contribute seven equations each. -/
noncomputable def linearRelations (B : GenusTwelve.Net k) :
    Submodule k (polyGrading k orderedDimension 1) :=
  Submodule.span k
    (Set.range (fun q : Fin 3 ↪ Fin 7 => orderedVariable k q +
      orderedVariable k ((Equiv.swap (0 : Fin 3) 1).toEmbedding.trans q)) ∪
     Set.range (fun q : Fin 3 ↪ Fin 7 => orderedVariable k q +
      orderedVariable k ((Equiv.swap (1 : Fin 3) 2).toEmbedding.trans q)) ∪
     Set.range (fun p : Fin 3 × Fin 7 => GenusTwelve.contraction (B p.1) p.2))

/-- The kernel basis cuts out the whole thirteen-plane over the original field. -/
def LinearThirteenPlane (b : AlgebraicGeometry.Proj (polyGrading k 13) ⟶ GenusTwelve.Plane k)
    (L : Fin 196 → polyGrading k orderedDimension 1) : Prop :=
  IsClosedImmersion b ∧ b ≫ projToSpecCoeff k orderedDimension = projToSpecCoeff k 13 ∧
  b.ker = (⨆ i : Fin 196, PanelG.RegularCut.equationIdeal (L i)) ∧
  Nonempty (PanelG.RegularCut.cutTwist b 1 ≅ twistingSheaf (polyGrading k 13) 1)

/-- The ordered ambient sections give all the anticanonical sections.
The stated relations account for the entire linear kernel. -/
def LinearRestriction (j : X ⟶ GenusTwelve.Plane k) (B : GenusTwelve.Net k) : Prop :=
  Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k orderedDimension) 1)) ∧
  ∀ F : polyGrading k orderedDimension 1,
    pullbackSectionTop j (twistingSheaf (polyGrading k orderedDimension) 1)
      (degreeSection (polyGrading k orderedDimension) 1 F) = 0 ↔ F ∈ linearRelations B

/-- The given threefold is the whole common isotropic locus, with the
complete anticanonical embedding and the polarized identification over k. -/
def Presentation (s : X ⟶ Spec (.of k)) : Prop :=
  ∃ (B : GenusTwelve.Net k)
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 13))
    (b : AlgebraicGeometry.Proj (polyGrading k 13) ⟶ GenusTwelve.Plane k)
    (j : X ⟶ GenusTwelve.Plane k)
    (L : Fin 196 → polyGrading k orderedDimension 1),
    LinearIndependent k B ∧ GenusTwelve.Admissible B ∧
    IsClosedImmersion i ∧ LowGenus.CompletePolarization s i ∧
    LinearIndependent k L ∧ Submodule.span k (Set.range L) = linearRelations B ∧
    LinearThirteenPlane b L ∧ i ≫ b = j ∧
    IsClosedImmersion j ∧ j ≫ projToSpecCoeff k orderedDimension = s ∧
    j.ker = GenusTwelve.sectionIdeal B ∧ j.ker = GenusTwelve.grassmannianIdeal k ⊔ b.ker ∧
    GenusTwelve.SuppliedIdentification s j B ∧
    Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ sheafDual (canonicalBundle s)) ∧
    LinearRestriction j B

end FanoThreefolds.PanelE.GenusTwelveRecognition
