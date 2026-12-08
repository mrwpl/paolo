import FanoThreefolds.DoubleSolidProposal
import FanoThreefolds.CubicDegree

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (isCoherent_twistingSheaf_polyGrading twistTensorIsoTwist)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

attribute [local instance] doubleSolidTwistInvertible
@[instance_reducible] noncomputable local instance solidGenerationDegreeMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable (k : Type u) [Field k]

private theorem positiveTwistEuler (a : ℕ) :
    @eulerCharacteristic k _ _ (projToSpecCoeff k 3) inferInstance (doubleSolidTwist k a)
        (isCoherent_twistingSheaf_polyGrading k 3 a) = ((4 + a - 1).choose a : ℕ) := by
  let p := projToSpecCoeff k 3
  let L := doubleSolidTwist k (a : ℤ)
  letI : L.IsCoherent := isCoherent_twistingSheaf_polyGrading k 3 a
  have cmp (q : ℕ) : Module.finrank k (cohomologyOverField k p L q) =
      Module.finrank k (twistCohomology k 3 (a : ℤ) q) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 L q).toLinearEquiv.finrank_eq
  have vanish (q : ℕ) (hq : q ≠ 0) : Module.finrank k (twistCohomology k 3 (a : ℤ) q) = 0 := by
    have hzero : Limits.IsZero (twistCohomology k 3 (a : ℤ) q) := by
      by_cases h3 : q = 3
      · subst q
        exact isZero_twistCohomology_top_of_lt k 2 (by omega)
      · exact isZero_twistCohomology k 3 (a : ℤ) q (by omega)
    letI := ModuleCat.subsingleton_of_isZero hzero
    exact Module.finrank_zero_of_subsingleton
  change eulerCharacteristic k p L = _
  rw [eulerCharacteristic_eq_finsum]
  simp only [cmp]
  rw [finsum_eq_single _ 0 (fun q hq => by simp [vanish q hq]), pow_zero, one_mul,
    (twistCohomologyIsoHomogeneous k 3 (a : ℤ) (by omega)).toLinearEquiv.finrank_eq,
    MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin] <;> simp

/-- The cube of the actual hyperplane invertible sheaf on polynomial projective
three-space is one, calculated by the defining finite difference of Euler characteristics. -/
theorem doubleSolidBase_hyperplaneCube (hd : topologicalKrullDim (DoubleSolidBase k) = 3) :
    selfIntersectionNumber k (projToSpecCoeff k 3) (𝟙 _) 3 hd.le (doubleSolidTwist k 1) = 1 := by
  let T := doubleSolidTwist k
  let A := polyGrading k 3
  letI (a : ℤ) : (T a).IsCoherent := isCoherent_twistingSheaf_polyGrading k 3 a
  let zero : T 0 ≅ 𝟙_ (DoubleSolidBase k).Modules :=
    Stacks.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit A
  let add (a : ℤ) : T a ⊗ T 1 ≅ T (a + 1) := twistTensorIsoTwist A
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) a 1 (a+1) rfl
  have eqn := selfIntersectionCube_eq_euler (projToSpecCoeff k 3) hd.le T zero add
  have χ₀ := positiveTwistEuler k 0
  have χ₁ := positiveTwistEuler k 1
  have χ₂ := positiveTwistEuler k 2
  have χ₃ := positiveTwistEuler k 3
  change eulerCharacteristic k (projToSpecCoeff k 3) (T 0) = 1 at χ₀
  change eulerCharacteristic k (projToSpecCoeff k 3) (T 1) = 4 at χ₁
  change eulerCharacteristic k (projToSpecCoeff k 3) (T 2) = 10 at χ₂
  change eulerCharacteristic k (projToSpecCoeff k 3) (T 3) = 20 at χ₃
  rw [eqn, χ₀, χ₁, χ₂, χ₃] <;> decide

end FanoThreefolds
