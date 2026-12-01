import Negativity.FiniteMapDegreeSemanticStalkFiber
import Negativity.ProjectiveLocalFiberLength

/-! Naturality of the affine-localization models of scheme stalks under a
morphism, and invariance of quotient-length order under their equivalences. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem ring_ord_toNat_eq_of_ringEquiv
    (R S : Type*) [CommRing R] [CommRing S]
    (e : R ≃+* S) (r : R) :
    (Ring.ord R r).toNat = (Ring.ord S (e r)).toNat := by
  have h := principalQuotient_length_eq_of_ringEquiv R S e r
  exact congrArg ENat.toNat (by simpa only [Ring.ord] using h)

theorem finiteMap_affineLocalization_stalkMap_square
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (x : f ⁻¹ᵁ U) :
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
    let Eq := affineOpen_localizationEquivStalk X V hV x
    Eq.toRingEquiv.toRingHom.comp
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
    (f.stalkMap x.1).hom.comp Ep.toRingEquiv.toRingHom := by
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
  change Eq.toRingEquiv.toRingHom.comp
    (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
    (f.stalkMap x.1).hom.comp Ep.toRingEquiv.toRingHom
  apply IsLocalization.ringHom_ext p.primeCompl
  apply RingHom.ext
  intro r
  simp only [RingHom.comp_apply]
  rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p)
    (Localization.AtPrime q) r]
  rw [IsScalarTower.algebraMap_apply R S (Localization.AtPrime q) r]
  change Eq (algebraMap S (Localization.AtPrime q) ((f.app U).hom r)) =
    (f.stalkMap x.1) (Ep (algebraMap R (Localization.AtPrime p) r))
  rw [Eq.commutes, Ep.commutes]
  exact (Scheme.Hom.germ_stalkMap_apply f U x.1 x.2 r).symm

end Negativity
