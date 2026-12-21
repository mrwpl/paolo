import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.IdealSheafOfHypersurface
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic
import StacksFrontier.AlgebraicGeometry.Conormal.AdjunctionFormula
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.Components
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection

open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The scheme-theoretic ideal of the given cubic section on polynomial projective four-space. -/
noncomputable def cubicIdeal (k : Type u) [Field k] (F : polyGrading k 4 3) :
    (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (3 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 4) (3 : ℤ)) (degreeSection (polyGrading k 4) 3 F)

/-- The restriction of the ambient Serre twist along the supplied embedding. -/
noncomputable abbrev restrictedTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (a : ℤ) : X.Modules :=
  (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 4) a)

/-- The intrinsic sheaf of top forms for relative dimension three. -/
noncomputable abbrev canonicalBundle {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : X.Modules := Scheme.Hom.relativeDifferentialForms s 3

noncomputable abbrev sheafDual {X : Scheme.{u}} (L : X.Modules) : X.Modules :=
  Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatSheaf.2 L

/-- Geometry, canonical sheaf and numerical intersection on the given source scheme. -/
def CubicThreefoldConclusion {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) : Prop :=
  let s := j ≫ projToSpecCoeff k 4
  let H := restrictedTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ restrictedTwist j (-2)) ∧ Nonempty (w ≅ sheafDual (H ⊗ H)) ∧
      Nonempty (A ≅ H ⊗ H) ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3 ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 24

/-- A smooth nonzero cubic hypersurface in polynomial projective four-space over k. -/
def CubicThreefoldStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 3), (F : MvPolynomial (Fin 5) k) ≠ 0 →
      j.ker = cubicIdeal k F → Smooth (j ≫ projToSpecCoeff k 4) → CubicThreefoldConclusion j

end FanoThreefolds
