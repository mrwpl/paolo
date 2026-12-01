import Negativity.DegreeSemanticGlobalFiber
import Negativity.FiniteMapDegreeSemanticImageCodim

/-! Birational invariance of each ground-field-weighted principal-divisor
coefficient under the intrinsic finite normalization, including the
generic-point fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem proper_curve_rational_groundWeightedOrder_eq_normalizedGlobalFiberSum
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (h : C.functionField) (hh : h ≠ 0) (x : C) :
    let Nscheme := normalizeScheme C
    letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
    letI : IsNoetherian Nscheme :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
    let f := normalizeMap C
    letI : IsFinite f := normalizeMap_isFinite_of_proper_curve k C sC hC
    letI : Surjective f := normalizeMap_surjective C
    letI : IsDominant f := inferInstance
    let hmap : f (genericPoint Nscheme) = genericPoint C :=
      dominant_map_genericPoint f
    letI : Finite {y : Nscheme // f y = x} :=
      normalizedCurve_globalFiber_finite k C sC hC x
    letI : Fintype {y : Nscheme // f y = x} := Fintype.ofFinite _
    ∑ y : {y : Nscheme // f y = x},
      (Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1 : ℚ) *
        ((f ≫ sC).residueDegree y.1 : ℚ) =
      (C.ord h x : ℚ) * (sC.residueDegree x : ℚ) := by
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
  let Nscheme := normalizeScheme C
  letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
  letI : IsNoetherian Nscheme :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  let f := normalizeMap C
  letI : IsFinite f := normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  let hmap : f (genericPoint Nscheme) = genericPoint C :=
    dominant_map_genericPoint f
  letI : Finite {y : Nscheme // f y = x} :=
    normalizedCurve_globalFiber_finite k C sC hC x
  letI : Fintype {y : Nscheme // f y = x} := Fintype.ofFinite _
  by_cases hx : coheight x = 1
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      C.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let xu : U := ⟨x, hxU⟩
    letI : Nonempty U := ⟨xu⟩
    letI : Finite {y : f ⁻¹ᵁ U // f y.1 = xu.1} :=
      normalizedCurveFiber_finite k C sC hC U xu
    letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = xu.1} := Fintype.ofFinite _
    have hlocal := proper_curve_rational_groundWeightedOrder_eq_normalizedFiberSum
      k C sC hC U hU xu hx h hh
    dsimp only at hlocal ⊢
    have hlocalQ := congrArg (fun z : ℤ => (z : ℚ)) hlocal
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hlocalQ
    calc
      (∑ y : {y : Nscheme // f y = x},
          (Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1 : ℚ) *
            ((f ≫ sC).residueDegree y.1 : ℚ)) =
          (∑ y : {y : f ⁻¹ᵁ U // f y.1 = xu.1},
            (Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1.1 : ℚ) *
              ((f ≫ sC).residueDegree y.1.1 : ℚ)) :=
        Fintype.sum_equiv (normalizationAffineFiberEquiv C U xu).symm
          (fun y : {y : Nscheme // f y = x} =>
            (Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1 : ℚ) *
              ((f ≫ sC).residueDegree y.1 : ℚ))
          (fun y : {y : f ⁻¹ᵁ U // f y.1 = xu.1} =>
            (Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1.1 : ℚ) *
              ((f ≫ sC).residueDegree y.1.1 : ℚ))
          (by intro y; rfl)
      _ = (C.ord h x : ℚ) * (sC.residueDegree x : ℚ) := hlocalQ.symm
  · have hxzero : C.ord h x = 0 := C.ord_eq_zero_of_coheight_neq_one hx h
    have hyzero (y : {y : Nscheme // f y = x}) :
        Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1 = 0 := by
      by_contra hne
      have hy : coheight y.1 = 1 := by
        by_contra hco
        exact hne (Nscheme.ord_eq_zero_of_coheight_neq_one hco _)
      have hx' := finiteMap_image_coheight_one f hC y.1 hy
      rw [y.2] at hx'
      exact hx hx'
    dsimp only
    rw [hxzero]
    simp only [Int.cast_zero, zero_mul]
    change (∑ y : {y : Nscheme // f y = x},
      (Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1 : ℚ) *
        ((f ≫ sC).residueDegree y.1 : ℚ)) = 0
    simp [hyzero]

end Negativity
