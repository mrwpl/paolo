import Negativity.DegreeSemanticNormalizedFractionPullback

/-! The signed local normalization identity for a rational function
represented by a nonzero stalk numerator and denominator. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem proper_curve_rational_groundWeightedOrder_eq_normalizedFiberSum_of_fraction
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) (hx : coheight x.1 = 1)
    (h : C.functionField)
    (a b : C.presheaf.stalk x.1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : h = (algebraMap (C.presheaf.stalk x.1) C.functionField a) /
      (algebraMap (C.presheaf.stalk x.1) C.functionField b)) :
    let Nscheme := normalizeScheme C
    letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
    letI : IsNoetherian Nscheme :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
    let f := normalizeMap C
    letI : Surjective f := normalizeMap_surjective C
    letI : IsDominant f := inferInstance
    let hmap : f (genericPoint Nscheme) = genericPoint C :=
      dominant_map_genericPoint f
    letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
      normalizedCurveFiber_finite k C sC hC U x
    letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
    C.ord h x.1 * (sC.residueDegree x.1 : ℤ) =
      ∑ y : {y : f ⁻¹ᵁ U // f y.1 = x.1},
        Nscheme.ord (dominantFunctionFieldHom f hmap h) y.1.1 *
          ((f ≫ sC).residueDegree y.1.1 : ℤ) := by
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
  let Nscheme := normalizeScheme C
  letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
  letI : IsNoetherian Nscheme :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  let f := normalizeMap C
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  let hmap : f (genericPoint Nscheme) = genericPoint C :=
    dominant_map_genericPoint f
  letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
    normalizedCurveFiber_finite k C sC hC U x
  letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
  have hsum := proper_curve_stalk_fraction_groundWeightedOrder_eq_normalizedFiberSum
    k C sC hC U hU x hx a b ha hb
  dsimp only at hsum ⊢
  rw [hab]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [normalizedCurve_stalkFraction_pullback C U x y a b]

end Negativity
