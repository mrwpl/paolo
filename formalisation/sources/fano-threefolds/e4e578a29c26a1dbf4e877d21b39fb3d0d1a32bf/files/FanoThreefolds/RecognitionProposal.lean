import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionProposalMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Very ampleness over the specified field by a projective-space closed immersion. -/
def PolarizationVeryAmple {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)),
    IsClosedImmersion i ∧ i ≫ projToSpecCoeff k n = s ∧
      Nonempty ((Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) 1) ≅ H)

/-- A cubic presentation realizing this very polarization on the supplied source. -/
def HasPolarizedCubicPresentation {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)), IsClosedImmersion j ∧
    j ≫ projToSpecCoeff k 4 = s ∧ Nonempty (restrictedTwist j 1 ≅ H) ∧
    ∃ F : polyGrading k 4 3, (F : MvPolynomial (Fin 5) k) ≠ 0 ∧ j.ker = cubicIdeal k F

def IntrinsicCubicRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H],
    Scheme.Modules.IsAmple X H → Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3 →
    Module.finrank k (globalSectionsOverField k s H) = 5 ∧
      PolarizationVeryAmple s H ∧ HasPolarizedCubicPresentation s H

end FanoThreefolds
