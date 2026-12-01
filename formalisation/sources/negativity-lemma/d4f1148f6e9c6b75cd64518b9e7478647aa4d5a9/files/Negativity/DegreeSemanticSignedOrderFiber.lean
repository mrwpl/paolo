import Negativity.DegreeSemanticNormalizedFractionOrder

/-! Pointwise birational invariance of the signed weighted order of a
rational stalk fraction under finite normalization of a singular proper
integral curve. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem proper_curve_stalk_fraction_groundWeightedOrder_eq_normalizedFiberSum
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : U) (hx : coheight x.1 = 1)
    (a b : C.presheaf.stalk x.1) (ha : a ≠ 0) (hb : b ≠ 0) :
    let Nscheme := normalizeScheme C
    letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
    letI : IsNoetherian Nscheme :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
    let f := normalizeMap C
    letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
      normalizedCurveFiber_finite k C sC hC U x
    letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
    C.ord ((algebraMap (C.presheaf.stalk x.1) C.functionField a) /
      (algebraMap (C.presheaf.stalk x.1) C.functionField b)) x.1 *
      (sC.residueDegree x.1 : ℤ) =
      ∑ y : {y : f ⁻¹ᵁ U // f y.1 = x.1},
        let N := Nscheme.presheaf.stalk y.1.1
        let ψ : C.presheaf.stalk x.1 →+* N := by
          let g := (f.stalkMap y.1.1).hom
          rw [y.2] at g
          exact g
        Nscheme.ord ((algebraMap N Nscheme.functionField (ψ a)) /
          (algebraMap N Nscheme.functionField (ψ b))) y.1.1 *
          ((f ≫ sC).residueDegree y.1.1 : ℤ) := by
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
  let Nscheme := normalizeScheme C
  letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
  letI : IsNoetherian Nscheme :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  let f := normalizeMap C
  letI : Finite {y : f ⁻¹ᵁ U // f y.1 = x.1} :=
    normalizedCurveFiber_finite k C sC hC U x
  letI : Fintype {y : f ⁻¹ᵁ U // f y.1 = x.1} := Fintype.ofFinite _
  have hsum := proper_curve_stalk_fraction_groundWeight_eq_normalizedFiberSum
    k C sC hC U hU x hx a b ha hb
  dsimp only at hsum ⊢
  rw [hsum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [normalizedCurve_stalkFraction_order_eq_length_sub
    k C sC hC U x hx y a b ha hb]

end Negativity
