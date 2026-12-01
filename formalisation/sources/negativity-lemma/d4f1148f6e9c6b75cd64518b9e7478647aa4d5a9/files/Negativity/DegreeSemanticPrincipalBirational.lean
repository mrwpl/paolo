import Negativity.DegreeSemanticRationalOrderAllFibers
import Negativity.FiniteMapDegreeSemanticGlobalRegroup
import Negativity.PrincipalCurveDegree
import Negativity.DegreeProperCurveNoetherian

/-! Weighted principal-divisor degree is invariant under the intrinsic
finite normalization of an arbitrary-field proper integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem principalCurveDegree_normalization
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (h : C.functionField) (hh : h ≠ 0) :
    letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
    let Nscheme := normalizeScheme C
    letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
    letI : IsNoetherian Nscheme :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    letI : IsProper (normalizeMap C ≫ sC) :=
      normalizeStructure_isProper_of_proper_curve k C sC hC
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    let f := normalizeMap C
    letI : Surjective f := normalizeMap_surjective C
    letI : IsDominant f := inferInstance
    let hmap : f (genericPoint Nscheme) = genericPoint C :=
      dominant_map_genericPoint f
    principalCurveDegree (f ≫ sC) (dominantFunctionFieldHom f hmap h) =
      principalCurveDegree sC h := by
  classical
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
  let Nscheme := normalizeScheme C
  letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
  letI : IsNoetherian Nscheme :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsProper (normalizeMap C ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  let f := normalizeMap C
  letI : IsFinite f := normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  let hmap : f (genericPoint Nscheme) = genericPoint C :=
    dominant_map_genericPoint f
  let hN := dominantFunctionFieldHom f hmap h
  let w : Nscheme → ℚ := fun y =>
    (Nscheme.ord hN y : ℚ) * ((f ≫ sC).residueDegree y : ℚ)
  let v : C → ℚ := fun x =>
    (C.ord h x : ℚ) * (sC.residueDegree x : ℚ)
  have hw : (Function.support w).Finite := by
    apply (finite_principal_order_support_all Nscheme hN).subset
    intro y hy
    change (Nscheme.ord hN y : ℚ) *
      ((f ≫ sC).residueDegree y : ℚ) ≠ 0 at hy
    intro hz
    exact hy (by simp [hz])
  have hv : (Function.support v).Finite := by
    apply (finite_principal_order_support_all C h).subset
    intro x hx
    change (C.ord h x : ℚ) * (sC.residueDegree x : ℚ) ≠ 0 at hx
    intro hz
    exact hx (by simp [hz])
  have hfin (x : C) : (f ⁻¹' {x}).Finite := f.finite_preimage_singleton x
  have hfib (x : C) :
      letI : Fintype {y : Nscheme // f y = x} := (hfin x).fintype
      ∑ y : {y : Nscheme // f y = x}, w y.1 = v x := by
    have hpoint := proper_curve_rational_groundWeightedOrder_eq_normalizedGlobalFiberSum
      k C sC hC h hh x
    dsimp only at hpoint ⊢
    exact hpoint
  have hsum := finsum_scalar_of_finite_fiber_scalar f w v 1 hw hv hfin
    (fun x => by simpa only [one_mul] using hfib x)
  simp only [one_mul] at hsum
  change principalCurveDegree (f ≫ sC) hN = principalCurveDegree sC h
  simpa [principalCurveDegree, curveWeilDegree, AlgebraicCycle.degree_apply,
    principalQWeilDivisor_apply, w, v, nsmul_eq_mul, mul_comm] using hsum

end Negativity
