import Negativity.DegreeSemanticPrincipalBirational
import Negativity.PrincipalCurveDegreeNormal
import Negativity.NormalizationChartStalk
import Negativity.NormalizationFiniteDimensionExact

/-! Every principal rational divisor has degree zero on an arbitrary
proper integral curve over an arbitrary field, including singular and
inseparable cases. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem principalCurveDegree_proper_integral_curve
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (h : C.functionField) :
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    principalCurveDegree sC h = 0 := by
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  by_cases hh : h = 0
  · subst h
    exact principalCurveDegree_zero sC
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  let N := normalizeScheme C
  letI : IsIntegral N := normalizeScheme_isIntegral C
  letI : IsNoetherian N :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  let f := normalizeMap C
  letI : IsProper (f ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  let hmap : f (genericPoint N) = genericPoint C := dominant_map_genericPoint f
  have hbir := principalCurveDegree_normalization k C sC hC h hh
  change principalCurveDegree (f ≫ sC) (dominantFunctionFieldHom f hmap h) =
    principalCurveDegree sC h at hbir
  rw [← hbir]
  exact principalCurveDegree_normal N
    (normalizeScheme_krullDim_eq_one C hC)
    (normalizeScheme_stalk_integrallyClosed C) (f ≫ sC)
    (dominantFunctionFieldHom f hmap h)

end Negativity
