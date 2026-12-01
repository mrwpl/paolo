import Negativity.DegreeSemanticRationalOrderFiber

/-! Every nonzero rational function admits the stalk-fraction form needed
for the singular finite-normalization weighted-order formula. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem proper_curve_rational_groundWeightedOrder_eq_normalizedFiberSum
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) (hx : coheight x.1 = 1)
    (h : C.functionField) (hh : h ≠ 0) :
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
  let R := C.presheaf.stalk x.1
  obtain ⟨a, b, hbmem, hfrac⟩ := IsFractionRing.div_surjective R h
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hbmem
  have ha : a ≠ 0 := by
    intro hzero
    apply hh
    rw [← hfrac, hzero, map_zero]
    simp
  exact proper_curve_rational_groundWeightedOrder_eq_normalizedFiberSum_of_fraction
    k C sC hC U hU x hx h a b ha hb hfrac.symm

end Negativity
