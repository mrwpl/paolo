import Negativity.PrincipalCurveDegree

/-! The local order on a possibly singular integral curve is a principal
quotient length. This is the bridge needed to compare zeros and poles with
scheme-theoretic fibers without silently assuming DVR stalks. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem scheme_ord_of_regular_eq_local_length
    (C : Scheme.{u}) [IsIntegral C] [IsNoetherian C]
    {U : C.Opens} [Nonempty U] (x : C) (hxU : x ∈ U)
    (hx : coheight x = 1) (a : Γ(C, U)) (ha : a ≠ 0) :
    ∃ n : ℕ,
      Ring.ord (C.presheaf.stalk x) (C.presheaf.germ U x hxU a) = n ∧
      C.ord (C.germToFunctionField U a) x = n := by
  let g := C.presheaf.germ U x hxU a
  have hg : g ≠ 0 := by
    intro hzero
    apply ha
    apply germ_injective_of_isIntegral C x hxU
    simpa only [map_zero] using hzero
  haveI : Ring.KrullDimLE 1 (C.presheaf.stalk x) :=
    krullDimLE_of_coheight_le hx.le
  have hnonzero : g ∈ nonZeroDivisors (C.presheaf.stalk x) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr hg
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnonzero)
  refine ⟨n, hn.symm, ?_⟩
  rw [C.ord_eq_ordHom_of_coheight_eq_one hx]
  rw [← C.algebraMap_germ_eq_germToFunctionField hxU a]
  change Multiplicative.toAdd
    (((Ring.ordFrac (C.presheaf.stalk x))
      (algebraMap (C.presheaf.stalk x) C.functionField g)).unzeroD 1) = n
  rw [Ring.ordFrac_eq_ord (C.presheaf.stalk x) hg,
    Ring.ordMonoidWithZeroHom_eq_coe (C.presheaf.stalk x) hnonzero hn.symm]
  simp

end Negativity
