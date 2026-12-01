import Negativity.DegreeSemanticAssociatedNormalizationOrder
import Negativity.DegreeSemanticRationalOrderAllFibers

/-! The actual signed associated-Cartier sheaf divisor has the same
ground-field-weighted coefficient at each singular curve point as the
sum of its coefficients on the intrinsic normalization fiber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem CartierPresentation.associatedOrder_normalization_globalFiber
    {k : Type u} [Field k]
    {C Y : Scheme.{u}} [IsIntegral C]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (y₀ : Y)
    (h₀C : i.base (genericPoint C) ∈ P.chart y₀)
    (x : C) :
    letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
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
    let h₀N : (f ≫ i).base (genericPoint Nscheme) ∈ P.chart y₀ := by
      simpa [Scheme.Hom.comp_apply, hmap] using h₀C
    letI : Finite {y : Nscheme // f y = x} :=
      normalizedCurve_globalFiber_finite k C sC hC x
    letI : Fintype {y : Nscheme // f y = x} := Fintype.ofFinite _
    ∑ y : {y : Nscheme // f y = x},
      (P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀N y.1 : ℚ) *
        ((f ≫ sC).residueDegree y.1 : ℚ) =
      (P.associatedRationalSectionOrderFrom i y₀ h₀C x : ℚ) *
        (sC.residueDegree x : ℚ) := by
  classical
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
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
  let h₀N : (f ≫ i).base (genericPoint Nscheme) ∈ P.chart y₀ := by
    simpa [Scheme.Hom.comp_apply, hmap] using h₀C
  letI : Finite {y : Nscheme // f y = x} :=
    normalizedCurve_globalFiber_finite k C sC hC x
  letI : Fintype {y : Nscheme // f y = x} := Fintype.ofFinite _
  let y₁ := i.base x
  let hC₁ : i.base (genericPoint C) ∈ P.chart y₁ :=
    P.generic_mem_chart_of_mem i x y₁ (P.mem_chart y₁)
  let h := (P.transitionPullback i (genericPoint C) y₀ y₁ h₀C hC₁)⁻¹
  have hh : h ≠ 0 := inv_ne_zero
    (P.transitionPullback_ne_zero i (genericPoint C) y₀ y₁ h₀C hC₁)
  have hpoint := proper_curve_rational_groundWeightedOrder_eq_normalizedGlobalFiberSum
    k C sC hC h hh x
  dsimp only at hpoint ⊢
  calc
    (∑ y : {y : Nscheme // f y = x},
      (P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀N y.1 : ℚ) *
        ((f ≫ sC).residueDegree y.1 : ℚ)) =
      (∑ y : {y : Nscheme // f y = x},
        (Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1 : ℚ) *
          ((f ≫ sC).residueDegree y.1 : ℚ)) := by
            apply Finset.sum_congr rfl
            intro y _
            congr 1
            exact congrArg Int.cast (P.associatedOrder_comp_at_fiber
              f i hmap x y.1 y.2 y₀ h₀C h₀N)
    _ = (C.ord h x : ℚ) * (sC.residueDegree x : ℚ) := hpoint
    _ = (P.associatedRationalSectionOrderFrom i y₀ h₀C x : ℚ) *
          (sC.residueDegree x : ℚ) := by rfl

end Negativity
