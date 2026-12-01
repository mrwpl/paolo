import Negativity.DegreeDVRUnitCriterion
import Negativity.CartierMeromorphicSections

/-! A unit in the local ring spreads to an actual regular unit on an open
neighborhood. On a normal curve, zero rational order therefore means a
genuine local transition unit. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem isRegularUnitAt_of_stalkUnit
    (Y : Scheme.{u}) [IsIntegral Y]
    {h : Y.functionField} {x : Y}
    (v : (Y.presheaf.stalk x)ˣ)
    (hv : algebraMap (Y.presheaf.stalk x) Y.functionField v = h) :
    IsRegularUnitAt h x := by
  have hh : h ∈ stalkRegularSubring Y x := ⟨v, hv⟩
  obtain ⟨U, _, hx, a, ha⟩ :=
    exists_local_regular_representative Y hh ⊤ (Set.mem_univ x)
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  have hunitGerm : IsUnit (Y.presheaf.germ U x hx a) := by
    have heq : Y.presheaf.germ U x hx a = v := by
      apply IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField
      rw [Y.algebraMap_germ_eq_germToFunctionField hx a, ha]
      exact hv.symm
    rw [heq]
    exact v.isUnit
  have hxV : x ∈ Y.basicOpen a :=
    (Y.mem_basicOpen' a ⟨x, hx⟩).mpr hunitGerm
  let V := Y.basicOpen a
  let b : Γ(Y, V) := Y.presheaf.map (Y.basicOpen_le a).hom.op a
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨V, hxV, b, Y.toRingedSpace.isUnit_res_basicOpen a, ?_⟩
  have hres : Y.germToFunctionField V b = Y.germToFunctionField U a := by
    rw [← Y.presheaf.germ_res_apply (Y.basicOpen_le a).hom
      (genericPoint Y) (((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr
        (by simpa using (inferInstance : Nonempty V))) a]
  exact hres.trans ha

theorem normalCurve_ord_zero_isRegularUnitAt
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField) (hh : h ≠ 0)
    (x : C) (hx : coheight x = 1)
    (hord : C.ord h x = 0) :
    IsRegularUnitAt h x := by
  obtain ⟨v, hv⟩ := normalCurve_ord_zero_exists_stalkUnit
    C hC hnormal h hh x hx hord
  exact isRegularUnitAt_of_stalkUnit C v hv

end Negativity
