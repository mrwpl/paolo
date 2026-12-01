import Negativity.DegreeSemanticSignedNormalizationFiber
import Negativity.NormalizationFiniteDimensionExact
import Negativity.NormalizationFiniteConsequences
import Negativity.FiniteMapDegreeSemanticFiberCodim
import Negativity.FiniteMapDegreeSemanticStalkInjective

/-! The signed difference of actual normalization-stalk quotient lengths
is the ordinary scheme order of the pulled rational fraction at the
normalization point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

private theorem injective_stalkMap_of_fiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y)
    (hmap : f (genericPoint X) = genericPoint Y)
    (y : X) (x : Y) (h : f y = x) :
    Function.Injective (show Y.presheaf.stalk x →+* X.presheaf.stalk y from by
      let g := (f.stalkMap y).hom
      rw [h] at g
      exact g) := by
  cases h
  exact dominant_stalkMap_injective f hmap y

theorem normalizedCurve_stalkFraction_order_eq_length_sub
    (k : Type u) [Field k]
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (U : C.Opens) (x : U) (hx : coheight x.1 = 1)
    (y : {y : normalizeMap C ⁻¹ᵁ U // (normalizeMap C) y.1 = x.1})
    (a b : C.presheaf.stalk x.1) (ha : a ≠ 0) (hb : b ≠ 0) :
    let Nscheme := normalizeScheme C
    letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
    letI : IsNoetherian Nscheme :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    let f := normalizeMap C
    let N := Nscheme.presheaf.stalk y.1.1
    let ψ : C.presheaf.stalk x.1 →+* N := by
      let g := (f.stalkMap y.1.1).hom
      rw [y.2] at g
      exact g
    Nscheme.ord ((algebraMap N Nscheme.functionField (ψ a)) /
      (algebraMap N Nscheme.functionField (ψ b))) y.1.1 =
      (normalizedLocalParameterLengthNat C U x y a : ℤ) -
        (normalizedLocalParameterLengthNat C U x y b : ℤ) := by
  let Nscheme := normalizeScheme C
  let f := normalizeMap C
  let N := Nscheme.presheaf.stalk y.1.1
  let ψ : C.presheaf.stalk x.1 →+* N := by
    let g := (f.stalkMap y.1.1).hom
    rw [y.2] at g
    exact g
  letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
  letI : IsNoetherian Nscheme :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  have hmap : f (genericPoint Nscheme) = genericPoint C :=
    dominant_map_genericPoint f
  have hy : coheight y.1.1 = 1 := by
    apply finiteDominant_fiber_coheight_one
      (normalizeScheme_krullDim_eq_one C hC) f hmap y.1.1
    rw [y.2]
    exact hx
  have hψa : ψ a ≠ 0 := by
    intro hz
    apply ha
    exact injective_stalkMap_of_fiber f hmap y.1.1 x.1 y.2
      (by simpa only [map_zero] using hz)
  have hψb : ψ b ≠ 0 := by
    intro hz
    apply hb
    exact injective_stalkMap_of_fiber f hmap y.1.1 x.1 y.2
      (by simpa only [map_zero] using hz)
  have hord := schemeOrd_stalk_fraction_eq_length_sub
    Nscheme y.1.1 hy (ψ a) (ψ b) hψa hψb
  dsimp only at hord ⊢
  exact hord

end Negativity
