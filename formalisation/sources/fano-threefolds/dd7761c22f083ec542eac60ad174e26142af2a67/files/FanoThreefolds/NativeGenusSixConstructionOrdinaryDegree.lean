import FanoThreefolds.NativeGenusSixConstructionOrdinaryDivisor
import FanoThreefolds.PanelBSuppliedGrassmannianSection
import FanoThreefolds.PanelGRegularCutNumerics

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelB FanoThreefolds.PanelG.RegularCut
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
  recognitionDivisorInvertible Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- The third hyperplane preserves projective degree, so the second prefix
has the same degree as the original Plücker Grassmannian. -/
theorem prefix_two_degree (c : Fin 3 × Fin 10 → k) (good : IsSmoothExpectedSection k c) :
    embeddedHyperplanePower (prefixIdeal c 2) 4 (prefixNet_topologicalKrullDim c good 2).le = 5 := by
  obtain ⟨_,degree⟩ := Pentagon.GlobalSlice.plucker_sixth_over k
  have step := prefix_hyperplane_power_step c good 2 3
    (prefixNet_topologicalKrullDim c good 2).le (prefixNet_topologicalKrullDim c good 3)
  exact step.symm.trans ((prefixThree_cube_eq_grassmann_sixth c good).trans degree)

/-- The actual quadric cut multiplies that fourth power by two. Transport along
the supplied closed immersion computes the intrinsic threefold intersection. -/
theorem quadric_degree {X : Scheme.{u}}
    (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion v]
    (c : Fin 3 × Fin 10 → k) (good : IsSmoothExpectedSection k c) (Q : polyGrading k 9 2)
    (e : X ≅ (quadricDivisor c Q).subscheme) (triangle : e.hom ≫ divisorEmbedding c Q = v)
    (dim : topologicalKrullDim X = 3) :
    selfIntersectionNumber k (v ≫ projToSpecCoeff k 9) (𝟙 X) 3 dim.le (cutTwist v 1) = 10 := by
  let p := projToSpecCoeff k 9
  let H := twistingSheaf (polyGrading k 9) 1
  let i := (prefixIdeal c 2).subschemeι
  have dimD : topologicalKrullDim (quadricDivisor c Q).subscheme = 3 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans dim
  have dimP : topologicalKrullDim (prefixIdeal c 2).subscheme ≤ 4 :=
    (prefixNet_topologicalKrullDim c good 2).le
  have degree : intersectionNumber k p i 4 dimP (fun _ => H) = 5 :=
    (intersectionNumber_restricted_source p i 4 dimP (fun _ => H)).trans (prefix_two_degree c good)
  obtain ⟨hD,step⟩ := projectiveRegularCut_degree_step i ⟨2,Q⟩ (quadric_regular c good Q dimD) 3 dimP
  let b := divisorEmbedding c Q
  letI : IsClosedImmersion b :=
    inferInstanceAs (IsClosedImmersion ((quadricDivisor c Q).subschemeι ≫ i))
  have transport := intersectionNumber_of_iso_over p b e v triangle 3 hD dim.le (fun _ => H)
  refine (intersectionNumber_restricted_source p v 3 dim.le (fun _ => H)).symm.trans
    (transport.trans (step.trans ?_))
  change (2 : ℤ) * intersectionNumber k p i 4 dimP (fun _ => H) = 10
  rw [degree] <;> decide

end FanoThreefolds.PanelE.GenusSix.Ordinary
