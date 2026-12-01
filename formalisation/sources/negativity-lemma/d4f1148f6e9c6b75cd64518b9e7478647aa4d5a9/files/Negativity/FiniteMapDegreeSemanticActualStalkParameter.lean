import Negativity.FiniteMapDegreeSemanticStalkTransport

/-! The target-local uniformizer formula in actual scheme stalks.
The affine closed-point ideal need not be principal. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finiteMap_actualStalkParameter_order_eq_ramificationIdx
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (x : f ⁻¹ᵁ U)
    (t : Localization.AtPrime (hU.primeIdealOf ⟨f x.1, x.2⟩).asIdeal)
    (ht : IsLocalRing.maximalIdeal
      (Localization.AtPrime (hU.primeIdealOf ⟨f x.1, x.2⟩).asIdeal) =
        Ideal.span {t}) :
    let V := f ⁻¹ᵁ U
    let y : U := ⟨f x.1, x.2⟩
    let R := Γ(Y, U)
    let S := Γ(X, V)
    let p := (hU.primeIdealOf y).asIdeal
    let q := (hV.primeIdealOf x).asIdeal
    letI : Algebra R S := (f.app U).hom.toAlgebra
    letI : q.LiesOver p := by
      constructor
      have h := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
      rw [Scheme.Hom.appLE_eq_app] at h
      simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using h.symm
    letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
      Localization.AtPrime.algebraOfLiesOver p q
    letI := Y.presheaf.algebra_section_stalk y
    letI := X.presheaf.algebra_section_stalk x
    let Ep := affineOpen_localizationEquivStalk Y U hU y
    (Ring.ord (X.presheaf.stalk x.1)
      ((f.stalkMap x.1).hom (Ep t))).toNat = q.ramificationIdx R := by
  let V := f ⁻¹ᵁ U
  let y : U := ⟨f x.1, x.2⟩
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let q : Ideal S := (hV.primeIdealOf x).asIdeal
  letI : Algebra R S := (f.app U).hom.toAlgebra
  letI : q.LiesOver p := by
    constructor
    have h := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using h.symm
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  letI := Y.presheaf.algebra_section_stalk y
  letI := X.presheaf.algebra_section_stalk x
  let Ep := affineOpen_localizationEquivStalk Y U hU y
  let Eq := affineOpen_localizationEquivStalk X V hV x
  change (Ring.ord (X.presheaf.stalk x.1)
      ((f.stalkMap x.1).hom (Ep t))).toNat = q.ramificationIdx R
  have hsq := finiteMap_affineLocalization_stalkMap_square f U hU hV x
  change Eq.toRingEquiv.toRingHom.comp
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
    (f.stalkMap x.1).hom.comp Ep.toRingEquiv.toRingHom at hsq
  have hvalue : Eq (algebraMap (Localization.AtPrime p)
      (Localization.AtPrime q) t) = (f.stalkMap x.1).hom (Ep t) := by
    exact congrArg (fun g : Localization.AtPrime p →+* X.presheaf.stalk x.1 => g t) hsq
  rw [← hvalue]
  calc
    (Ring.ord (X.presheaf.stalk x.1)
        (Eq (algebraMap (Localization.AtPrime p)
          (Localization.AtPrime q) t))).toNat =
        (Ring.ord (Localization.AtPrime q)
          (algebraMap (Localization.AtPrime p)
            (Localization.AtPrime q) t)).toNat :=
      (ring_ord_toNat_eq_of_ringEquiv
        (Localization.AtPrime q) (X.presheaf.stalk x.1)
        Eq.toRingEquiv _).symm
    _ = q.ramificationIdx R :=
      finiteMap_stalkParameter_order_eq_ramificationIdx R S p q t ht

end Negativity
