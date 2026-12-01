import Negativity.CurveFiniteFibers
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The genuine projective line as Proj of the standard graded polynomial
ring in two variables. This is the target of the rational-function map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

abbrev projectiveLine (k : Type u) [Field k] : Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

private theorem standard_scalar_tower (k : Type u) [Field k] :
    IsScalarTower k ((MvPolynomial.homogeneousSubmodule (Fin 2) k) 0)
      (MvPolynomial (Fin 2) k) := by
  constructor
  intro x y z
  simp only [Algebra.smul_def]
  change ((x • y : (MvPolynomial.homogeneousSubmodule (Fin 2) k 0)) :
      MvPolynomial (Fin 2) k) * z =
      (MvPolynomial.C x) * (y.1 * z)
  simp only [Submodule.coe_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    mul_assoc]

private theorem standard_finite_type (k : Type u) [Field k] :
    Algebra.FiniteType ((MvPolynomial.homogeneousSubmodule (Fin 2) k) 0)
      (MvPolynomial (Fin 2) k) := by
  letI : IsScalarTower k ((MvPolynomial.homogeneousSubmodule (Fin 2) k) 0)
      (MvPolynomial (Fin 2) k) := standard_scalar_tower k
  exact Algebra.FiniteType.of_restrictScalars_finiteType k _ _

/-- The standard projective line is proper over its degree-zero coefficient
ring. Identifying that ring with `k` is a separate base-isomorphism step. -/
theorem projectiveLine_proper_over_degreeZero (k : Type u) [Field k] :
    letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
      MvPolynomial.gradedAlgebra
    IsProper (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) k)) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
    MvPolynomial.gradedAlgebra
  letI : Algebra.FiniteType ((MvPolynomial.homogeneousSubmodule (Fin 2) k) 0)
      (MvPolynomial (Fin 2) k) := standard_finite_type k
  infer_instance

private theorem degreeZero_algebraMap_surjective (k : Type u) [Field k] :
    Function.Surjective
      (algebraMap k ((MvPolynomial.homogeneousSubmodule (Fin 2) k) 0)) := by
  intro p
  have hp : p.1 ∈ (1 : Submodule k (MvPolynomial (Fin 2) k)) := by
    simpa only [MvPolynomial.homogeneousSubmodule_zero] using p.2
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hp
  refine ⟨r, ?_⟩
  apply Subtype.ext
  exact hr

/-- The degree-zero part of the standard graded ring is exactly the base
field, including the ring structure. -/
def degreeZeroRingEquiv (k : Type u) [Field k] :
    k ≃+* ((MvPolynomial.homogeneousSubmodule (Fin 2) k) 0) :=
  RingEquiv.ofBijective _ ⟨by
    intro x y h
    apply MvPolynomial.C_injective
    exact congrArg Subtype.val h,
    degreeZero_algebraMap_surjective k⟩

/-- The genuine structure morphism of `P¹ₖ`, using the proved identification
of the degree-zero homogeneous ring with `k`. -/
def projectiveLineStructureMap (k : Type u) [Field k] :
    projectiveLine k ⟶ Spec (.of k) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
    MvPolynomial.gradedAlgebra
  exact Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) k) ≫
    (Scheme.Spec.mapIso (degreeZeroRingEquiv k).toCommRingCatIso.op).hom

theorem projectiveLineStructureMap_isProper (k : Type u) [Field k] :
    IsProper (projectiveLineStructureMap k) := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
    MvPolynomial.gradedAlgebra
  letI : Algebra.FiniteType ((MvPolynomial.homogeneousSubmodule (Fin 2) k) 0)
      (MvPolynomial (Fin 2) k) := standard_finite_type k
  unfold projectiveLineStructureMap
  letI : IsIso (Scheme.Spec.mapIso
      (degreeZeroRingEquiv k).toCommRingCatIso.op).hom :=
    Iso.isIso_hom _
  exact (IsProper.comp_iff).mpr (projectiveLine_proper_over_degreeZero k)

end Negativity
