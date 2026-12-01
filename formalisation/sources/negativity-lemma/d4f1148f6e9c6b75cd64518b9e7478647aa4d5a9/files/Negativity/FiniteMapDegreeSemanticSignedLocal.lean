import Negativity.FiniteMapDegreeSemanticSignedParameter
import Negativity.FiniteMapDegreeSemanticSignedPower
import Negativity.FiniteMapDegreeSemanticStalkUnit

/-! Local signed order scaling for a target-stalk unit times an
integer power of a nonzero uniformizer. The source may be singular. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_schemeOrd_pullback_unit_uniformizer_zpow
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsLocallyNoetherian C]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (U : B.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (x : f ⁻¹ᵁ U) (hx : coheight x.1 = 1)
    (t : Localization.AtPrime
      (hU.primeIdealOf ⟨f x.1, x.2⟩).asIdeal)
    (ht : IsLocalRing.maximalIdeal
      (Localization.AtPrime
        (hU.primeIdealOf ⟨f x.1, x.2⟩).asIdeal) = Ideal.span {t})
    (htne : t ≠ 0)
    (v : (B.presheaf.stalk (f x.1))ˣ) (n : ℤ) :
    let V := f ⁻¹ᵁ U
    let R := Γ(B, U)
    let S := Γ(C, V)
    letI : Algebra R S := (f.app U).hom.toAlgebra
    let y : U := ⟨f x.1, x.2⟩
    let p := (hU.primeIdealOf y).asIdeal
    let q := (hV.primeIdealOf x).asIdeal
    letI : q.LiesOver p := by
      constructor
      have h := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
      rw [Scheme.Hom.appLE_eq_app] at h
      simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using h.symm
    letI := B.presheaf.algebra_section_stalk y
    let Ep := affineOpen_localizationEquivStalk B U hU y
    let π := algebraMap (B.presheaf.stalk y.1) B.functionField (Ep t)
    let α := algebraMap (B.presheaf.stalk y.1) B.functionField (v : _)
    C.ord (dominantFunctionFieldHom f hmap (α * π ^ n)) x.1 =
      n * (q.ramificationIdx R : ℤ) := by
  let V := f ⁻¹ᵁ U
  let R := Γ(B, U)
  let S := Γ(C, V)
  letI : Algebra R S := (f.app U).hom.toAlgebra
  let y : U := ⟨f x.1, x.2⟩
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let q : Ideal S := (hV.primeIdealOf x).asIdeal
  letI : q.LiesOver p := by
    constructor
    have h := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using h.symm
  letI := B.presheaf.algebra_section_stalk y
  let Ep := affineOpen_localizationEquivStalk B U hU y
  let π := algebraMap (B.presheaf.stalk y.1) B.functionField (Ep t)
  let α := algebraMap (B.presheaf.stalk y.1) B.functionField (v : B.presheaf.stalk y.1)
  let Φ := dominantFunctionFieldHom f hmap
  have hπ_stalk : Ep t ≠ 0 := by
    intro hzero
    apply htne
    apply Ep.injective
    simpa using hzero
  have hπ_field : π ≠ 0 := by
    intro hzero
    apply hπ_stalk
    apply IsFractionRing.injective (B.presheaf.stalk y.1) B.functionField
    simpa [π] using hzero
  have hΦπ : Φ π ≠ 0 := by
    intro hzero
    apply hπ_field
    apply dominantFunctionFieldHom_injective f hmap
    simpa [Φ] using hzero
  have hΦα : Φ α ≠ 0 := by
    have hunit : IsUnit (Φ α) :=
      (v.isUnit.map (algebraMap (B.presheaf.stalk y.1) B.functionField)).map Φ
    exact hunit.ne_zero
  have hunitOrd := dominant_schemeOrd_pullback_stalkUnit f hmap x.1 v
  have hπOrd := finiteDominant_schemeOrd_pullback_stalkParameter
    f hmap U hU hV x hx t ht htne
  change C.ord (Φ (α * π ^ n)) x.1 = n * (q.ramificationIdx R : ℤ)
  rw [map_mul, map_zpow₀, C.ord_mul hΦα (zpow_ne_zero n hΦπ),
    hunitOrd, schemeOrd_zpow C (Φ π) hΦπ n x.1, hπOrd]
  ring

end Negativity
