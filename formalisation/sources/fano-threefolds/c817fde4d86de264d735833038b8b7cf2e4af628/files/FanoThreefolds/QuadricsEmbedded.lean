import FanoThreefolds.QuadricsSuppliedFirst
import FanoThreefolds.CubicGeometry
import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- A supplied presentation is identified with the two successive Cartier cuts
over the original polynomial projective space. -/
theorem quadrics_exists_iterated_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) :
    let Q := quadricIdeal k F
    let D := (quadricIdeal k G).comap Q.subschemeι
    ∃ e : X ≅ D.subscheme, e.hom ≫ D.subschemeι ≫ Q.subschemeι = j := by
  intro Q D
  let i := D.subschemeι ≫ Q.subschemeι
  have eq : i.ker = j.ker := (quadrics_composite_kernel F G).trans ideal.symm
  let lift := IsClosedImmersion.lift i j eq.le
  letI : IsIso lift := IsClosedImmersion.isIso_lift i j eq
  exact ⟨asIso lift, IsClosedImmersion.lift_fac _ _ _⟩

/-- The regular pair lowers relative dimension from five to four and then three,
even when the intermediate quadric is singular. -/
theorem quadrics_iterated_relativeDimension {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) :
    let Q := quadricIdeal k F
    let D := (quadricIdeal k G).comap Q.subschemeι
    @RelativeDimension _ _ (D.subschemeι ≫ Q.subschemeι ≫ projToSpecCoeff k 5)
      (@locallyOfFiniteType_comp _ _ _ D.subschemeι _ (quadrics_cut_locallyOfFiniteType _)
        (@locallyOfFiniteType_comp _ _ _ Q.subschemeι _ (quadrics_cut_locallyOfFiniteType _)
          (quadrics_five_locallyOfFiniteType k))) 3 := by
  intro Q D
  let p := projToSpecCoeff k 5
  letI : LocallyOfFiniteType p := quadrics_five_locallyOfFiniteType k
  letI : LocallyOfFiniteType Q.subschemeι := quadrics_cut_locallyOfFiniteType _
  letI : LocallyOfFiniteType D.subschemeι := quadrics_cut_locallyOfFiniteType _
  letI : LocallyOfFiniteType (Q.subschemeι ≫ p) := locallyOfFiniteType_comp _ _
  have dimQ := quadrics_first_relativeDimension F (quadrics_pair_cancel F G reg).1
  exact relativeDimension_of_isRelativeEffectiveCartierDivisor (Q.subschemeι ≫ p) 3 dimQ D
    ⟨quadrics_second_cartier F G reg, flat_of_isField_stalk _ (fun x =>
      isField_stalk_Spec_field k ((D.subschemeι ≫ Q.subschemeι ≫ p) x))⟩

end FanoThreefolds
