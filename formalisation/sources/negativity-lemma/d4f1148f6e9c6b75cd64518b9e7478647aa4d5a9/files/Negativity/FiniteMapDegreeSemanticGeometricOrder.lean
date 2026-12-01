import Negativity.FiniteMapDegreeSemanticGeometricResidue
import Negativity.FiniteMapDegreeSemanticParameterOrder
import Negativity.ProjectiveLocalFiberLength

/-! A target local parameter pulls back with order equal to its actual
ramification index at a source stalk. Quotient length remains valid even
when that stalk is singular. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

theorem finiteMap_affine_localParameter_order_eq_ramificationIdx
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (x : f ⁻¹ᵁ U) (t : Γ(Y, U))
    (hp : (hU.primeIdealOf ⟨f x.1, x.2⟩).asIdeal = Ideal.span {t}) :
    let R := Γ(Y, U)
    let S := Γ(X, f ⁻¹ᵁ U)
    letI : Algebra R S := (f.app U).hom.toAlgebra
    (Ring.ord (X.presheaf.stalk x.1)
      (X.presheaf.germ (f ⁻¹ᵁ U) x.1 x.2 ((f.app U).hom t))).toNat =
      (hV.primeIdealOf x).asIdeal.ramificationIdx R := by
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
  change (Ring.ord (X.presheaf.stalk x.1)
    (X.presheaf.germ V x.1 x.2 ((f.app U).hom t))).toNat =
      q.ramificationIdx R
  rw [← finiteMap_localParameter_order_eq_ramificationIdx R S p q t hp]
  have hlen := affineOpen_localizedPrincipal_length_eq_stalk X V hV x
    ((f.app U).hom t)
  have hval : algebraMap R (Localization.AtPrime q) t =
      algebraMap S (Localization.AtPrime q) ((f.app U).hom t) := by
    exact IsScalarTower.algebraMap_apply R S (Localization.AtPrime q) t
  rw [hval]
  exact congrArg ENat.toNat (by simpa only [Ring.ord] using hlen.symm)

end Negativity
