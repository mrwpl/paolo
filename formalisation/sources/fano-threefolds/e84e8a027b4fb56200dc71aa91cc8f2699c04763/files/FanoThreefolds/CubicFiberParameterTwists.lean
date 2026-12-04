import FanoThreefolds.CubicFiberFamilyFiber
import FanoThreefolds.CubicFiberMonomialSections
import StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartGamma
import StacksFrontier.AlgebraicGeometry.ProjMapTwistDegreeSection.Basic

open CategoryTheory AlgebraicGeometry MvPolynomial Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading mem_span_X_of_mem_homogeneousSubmodule)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveCohomology (projModelTwistTransport projModelTwistTransport_app_top_degreeSection)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily

noncomputable section

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The coefficient variables already cover after extension of the original field. -/
theorem coefficient_irrelevant_le_span_image_one :
    (HomogeneousIdeal.irrelevant (coefficientGrading K)).toIdeal ≤
      Ideal.span (coefficientScalarHom k K '' (coefficientGrading k 1 : Set _)) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun d hd F hF => ?_
  refine Ideal.span_mono ?_ (mem_span_X_of_mem_homogeneousSubmodule hd hF)
  rintro _ ⟨i,rfl⟩
  exact ⟨X i, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X k i),
    MvPolynomial.map_X (algebraMap k K) i⟩

/-- Functorial transport of the actual tautological coefficient twist. -/
def coefficientScalarTwist (d : ℤ) :
    (Scheme.Modules.pullback (coefficientScalarMap k K)).obj (twistingSheaf (coefficientGrading k) d) ≅
      twistingSheaf (coefficientGrading K) d := by
  let ψ := coefficientScalarHom k K
  let hψ := coefficientScalar_irrelevant k K
  exact @asIso _ _ _ _ (Stacks.ProjTwistComparison.twistMap ψ hψ d)
    (Stacks.AlgebraicGeometry.TwistChartLocality.isIso_projTwistComparison
      (coefficientGrading k) (coefficientGrading K) ψ hψ d (coefficient_irrelevant_le_span_image_one k K))

theorem coefficientScalarTwist_coordinate (e : CubicExponents) :
    (coefficientScalarTwist k K 1).hom.app ⊤
      (pullbackGlobalSections (coefficientScalarMap k K) (coefficientLine k)
        (degreeSection _ 1 (coefficientLinearForm k e))) =
        degreeSection _ 1 (coefficientLinearForm K e) := by
  refine (congrArg ((coefficientScalarTwist k K 1).hom.app ⊤)
    (pullbackGlobalSections_eq_pullbackSectionTop (coefficientScalarMap k K) (coefficientLine k)
      (degreeSection _ 1 (coefficientLinearForm k e)))).trans ?_
  apply (Stacks.ProjTwistComparison.twistMap_degreeSection (coefficientScalarHom k K)
    (coefficientScalar_irrelevant k K) 1 (coefficientLinearForm k e)).trans
  apply congrArg (degreeSection (coefficientGrading K) 1)
  exact Subtype.ext (MvPolynomial.map_X _ _)

theorem ambient_cubic_monomial (e : CubicExponents) :
    (projModelTwistTransport 4 (algebraMap k K) 3).hom.app ⊤
      (pullbackGlobalSections (ambientScalarMap k K) (ambientCubicLine k)
        (degreeSection _ 3 (monomialCubic k e))) =
          degreeSection _ 3 (monomialCubic K e) := by
  refine (congrArg ((projModelTwistTransport 4 (algebraMap k K) 3).hom.app ⊤)
    (pullbackGlobalSections_eq_pullbackSectionTop (ambientScalarMap k K) (ambientCubicLine k)
      (degreeSection _ 3 (monomialCubic k e)))).trans ?_
  apply (projModelTwistTransport_app_top_degreeSection 4 (algebraMap k K) 3 (monomialCubic k e)).trans
  apply congrArg (degreeSection (polyGrading K 4) 3)
  apply Subtype.ext
  change MvPolynomial.map (algebraMap k K) (MvPolynomial.monomial e.val 1) =
    MvPolynomial.monomial e.val 1
  rw [MvPolynomial.map_monomial, map_one]

variable {K} in
def coefficientLineMap (c : CoefficientIndex → K) (a : CoefficientIndex) (ha : c a ≠ 0) :
    AlgebraicGeometry.Proj (polyGrading K 0) ⟶ coefficientProjectiveSpace K :=
  AlgebraicGeometry.Proj.map (Points.coefficientLineHom K c)
    (AlgebraicGeometry.Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective K c a ha))

variable {K} in
private theorem tuple_degree_one_cover (c : CoefficientIndex → K) (a : CoefficientIndex)
    (ha : c a ≠ 0) :
    (HomogeneousIdeal.irrelevant (polyGrading K 0)).toIdeal ≤
      Ideal.span (Points.coefficientLineHom K c '' (coefficientGrading K 1 : Set _)) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun d hd F hF => ?_
  refine Ideal.span_mono ?_ (mem_span_X_of_mem_homogeneousSubmodule hd hF)
  rintro _ ⟨i, rfl⟩
  let x : polyGrading K 0 1 :=
    ⟨X i, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X K i)⟩
  obtain ⟨b, hb⟩ := Proj.gradedAddHom_surjective_of_surjective (Points.coefficientLineHom K c)
    (Points.coefficientLineHom_surjective K c a ha) 1 x
  exact ⟨b.val, b.property, congrArg Subtype.val hb⟩

variable {K} in
def tupleTwist (c : CoefficientIndex → K) (a : CoefficientIndex) (ha : c a ≠ 0) :
    (Scheme.Modules.pullback (coefficientLineMap c a ha)).obj (coefficientLine K) ≅
      twistingSheaf (polyGrading K 0) (1 : ℤ) := by
  let ψ := Points.coefficientLineHom K c
  let hψ := Proj.irrelevant_le_map_of_surjective ψ (Points.coefficientLineHom_surjective K c a ha)
  exact @asIso _ _ _ _ (Stacks.ProjTwistComparison.twistMap ψ hψ 1)
    (Stacks.AlgebraicGeometry.TwistChartLocality.isIso_projTwistComparison
      (coefficientGrading K) (polyGrading K 0) ψ hψ 1 (tuple_degree_one_cover c a ha))

set_option maxHeartbeats 800000 in
/-- On the parameter line the e-th section is literally the chosen coefficient
times the single linear variable. This works even when that coefficient vanishes. -/
theorem tupleTwist_coordinate (c : CoefficientIndex → K) (a : CoefficientIndex) (ha : c a ≠ 0)
    (e : CubicExponents) :
    (tupleTwist c a ha).hom.app ⊤
      (pullbackGlobalSections (coefficientLineMap c a ha) (coefficientLine K)
        (degreeSection _ 1 (coefficientLinearForm K e))) =
      degreeSection (polyGrading K 0) 1
        (c (0,e) • ⟨X 0, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X K 0)⟩) := by
  refine (congrArg ((tupleTwist c a ha).hom.app ⊤)
    (pullbackGlobalSections_eq_pullbackSectionTop (coefficientLineMap c a ha) (coefficientLine K)
      (degreeSection _ 1 (coefficientLinearForm K e)))).trans ?_
  apply (Stacks.ProjTwistComparison.twistMap_degreeSection (Points.coefficientLineHom K c)
    (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective K c a ha))
    1 (coefficientLinearForm K e)).trans
  apply congrArg (degreeSection (polyGrading K 0) 1)
  apply Subtype.ext
  change MvPolynomial.eval₂Hom C (fun j => C (c j) * X (0 : Fin 1)) (X (0,e)) =
    c (0,e) • X (0 : Fin 1)
  rw [eval₂Hom_X', MvPolynomial.smul_eq_C_mul]

end
end FanoThreefolds.PanelB.CubicFamily
