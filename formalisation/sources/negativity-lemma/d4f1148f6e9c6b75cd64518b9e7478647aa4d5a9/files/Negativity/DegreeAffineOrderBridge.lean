import Negativity.DegreeAffineNormal
import Negativity.DegreeAffineHeightOne
import Negativity.DegreeNormalCodimOneUnit
import Negativity.DegreeStalkUnitDivisibility

/-! Zero scheme order of an affine rational ratio on all codimension-one
points gives both local divisibility conditions at every height-one prime
of the affine coordinate ring. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem affine_order_zero_gives_height_one_divisibility
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (U : Y.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (a b : Γ(Y, U)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hord : ∀ z : Y, ∀ hzU : z ∈ U, coheight z = 1 →
      Y.ord (Y.germToFunctionField U a /
        Y.germToFunctionField U b) z = 0)
    (P : Ideal Γ(Y, U)) [P.IsPrime] (hP : P.height = 1) :
    algebraMap Γ(Y, U) (Localization.AtPrime P) a ∈
        (Ideal.span {b}).map
          (algebraMap Γ(Y, U) (Localization.AtPrime P)) ∧
      algebraMap Γ(Y, U) (Localization.AtPrime P) b ∈
        (Ideal.span {a}).map
          (algebraMap Γ(Y, U) (Localization.AtPrime P)) := by
  let R := Γ(Y, U)
  let K := Y.functionField
  let p : Spec Γ(Y, U) := ⟨P, inferInstance⟩
  let w : U.toScheme := hU.isoSpec.inv p
  let z : Y := w.1
  have hzU : z ∈ U := w.2
  have hpw : (hU.primeIdealOf w).asIdeal = P := by
    have hpoint : hU.isoSpec.hom (hU.isoSpec.inv p) = p := by
      simpa using congrArg (fun f : Spec Γ(Y, U) ⟶ Spec Γ(Y, U) => f p)
        hU.isoSpec.inv_hom_id
    exact congrArg PrimeSpectrum.asIdeal hpoint
  have hz : coheight z = 1 := by
    rw [← affineOpen_primeIdealOf_height_eq_coheight U hU z hzU,
      show (hU.primeIdealOf ⟨z, hzU⟩).asIdeal = P from hpw, hP]
  let g : K := Y.germToFunctionField U a / Y.germToFunctionField U b
  haveI : IsFractionRing R K :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  have hg : g ≠ 0 := by
    change algebraMap R K a / algebraMap R K b ≠ 0
    exact div_ne_zero
      ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr ha)
      ((IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hb)
  obtain ⟨v, hv⟩ := normalScheme_ord_zero_exists_stalkUnit
    Y hnormal g hg z hz (hord z hzU hz)
  let S := Y.presheaf.stalk z
  letI : Algebra R S :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf w
  letI : IsLocalization.AtPrime S P :=
    hU.isLocalization_stalk' p hzU
  letI : IsScalarTower R S K := functionField_isScalarTower Y U w
  have hv' : algebraMap S K v = algebraMap R K a / algebraMap R K b := hv
  exact local_unit_ratio_gives_AtPrime_divisibility P a b hb v hv'

end Negativity
