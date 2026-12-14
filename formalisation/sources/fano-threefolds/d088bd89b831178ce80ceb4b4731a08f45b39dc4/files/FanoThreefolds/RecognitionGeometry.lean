import FanoThreefolds.RecognitionGeometryImage
import FanoThreefolds.RecognitionSections

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (tensorPowModule)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionGeometryPresentationMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A supplied hyperplane embedding of the intrinsic polarization has a nonzero cubic
as its scheme-theoretic equation, over the given field and on the supplied scheme. -/
theorem cubicPresentation_of_polarized_fourSpace_embedding
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (triangle : j ≫ projToSpecCoeff k 4 = s) (e : restrictedTwist j 1 ≅ H) :
    HasPolarizedCubicPresentation s H := by
  subst s
  let s := j ≫ projToSpecCoeff k 4
  letI : IsIntegral X := (inferInstance : IsProjectiveVariety k s).toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s
    (inferInstance : IsProjectiveVariety k s).isProjective
  letI := embeddedTwist_coherent j (-2)
  letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s (tensorPowModule X H (-2))
  have hχ : embeddedTwistEuler j (-2) = -1 :=
    (eulerCharacteristic_eq_of_iso k s (restrictedTwistIsoPolarizationPower j H e (-2))).trans
      (recognitionEulerInverseSquare s hd H ample square)
  exact ⟨j, inferInstance, rfl, ⟨e⟩, exists_cubic_of_embedded_inverseSquare j hd hχ⟩

end FanoThreefolds
