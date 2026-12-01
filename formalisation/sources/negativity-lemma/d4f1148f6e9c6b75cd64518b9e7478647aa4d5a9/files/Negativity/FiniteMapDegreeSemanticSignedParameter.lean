import Negativity.FiniteMapDegreeSemanticStalkOrd
import Negativity.FiniteMapDegreeSemanticStalkInjective
import Negativity.FiniteMapDegreeSemanticActualStalkParameter

/-! Signed rational order of the pullback of a nonzero target local
uniformizer, expressed by the affine ramification index. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_schemeOrd_pullback_stalkParameter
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
    (htne : t ≠ 0) :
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
    C.ord (dominantFunctionFieldHom f hmap
      (algebraMap (B.presheaf.stalk y.1) B.functionField (Ep t))) x.1 =
      (q.ramificationIdx R : ℤ) := by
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
  have hz : Ep t ≠ 0 := by
    intro hzero
    apply htne
    apply Ep.injective
    simpa using hzero
  have hsource : (f.stalkMap x.1).hom (Ep t) ≠ 0 := by
    intro hzero
    apply hz
    apply dominant_stalkMap_injective f hmap x.1
    simpa using hzero
  have hcomp := dominantFunctionFieldHom_stalk_apply f hmap x.1 (Ep t)
  change C.ord (dominantFunctionFieldHom f hmap
    (algebraMap (B.presheaf.stalk y.1) B.functionField (Ep t))) x.1 =
      (q.ramificationIdx R : ℤ)
  rw [hcomp]
  rw [schemeOrd_algebraMap_stalk_eq_length C x.1 hx _ hsource]
  exact_mod_cast finiteMap_actualStalkParameter_order_eq_ramificationIdx
    f U hU hV x t ht

end Negativity
