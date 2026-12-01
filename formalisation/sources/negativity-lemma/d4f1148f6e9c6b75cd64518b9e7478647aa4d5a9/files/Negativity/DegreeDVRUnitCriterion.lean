import Negativity.NormalCurveDVR

/-! A local codimension-one unit criterion on a normal curve. This is the
dimension-one piece of the Q-Cartier transition problem; the higher-
dimensional normal-domain intersection theorem remains separate. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

/-- On a normal Noetherian curve, a nonzero rational function of zero order
at a codimension-one point is the image of a unit of the actual stalk. -/
theorem normalCurve_ord_zero_exists_stalkUnit
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    (hC : Order.krullDim C = 1)
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField) (hh : h ≠ 0)
    (x : C) (hx : coheight x = 1)
    (hord : C.ord h x = 0) :
    ∃ v : (C.presheaf.stalk x)ˣ,
      algebraMap (C.presheaf.stalk x) C.functionField v = h := by
  letI : IsDiscreteValuationRing (C.presheaf.stalk x) :=
    normalCurve_stalk_isDVR C hC hnormal x hx
  have hval : Ring.ordFrac (C.presheaf.stalk x) h = 1 := by
    have hv := (C.ord_eq_iff hx hh).mp hord
    change Ring.ordFrac (C.presheaf.stalk x) h =
      Multiplicative.ofAdd (0 : ℤ) at hv
    simpa using hv
  have hmem : h ∈ MonoidHom.mker (Ring.ordFrac (C.presheaf.stalk x)) := hval
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hmem
  obtain ⟨a, ha, hmap⟩ := Submonoid.mem_map.mp hmem
  exact ⟨ha.unit, by simpa [ha.unit_spec] using hmap⟩

end Negativity
