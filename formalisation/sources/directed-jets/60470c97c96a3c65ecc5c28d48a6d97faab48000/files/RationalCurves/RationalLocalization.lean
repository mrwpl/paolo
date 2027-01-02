import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! The generic value of a function on any nonempty principal open
of the parameter line. -/

namespace RationalCurves.Extension
noncomputable section
variable {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0)

def genericValue (hp : p ≠ 0) : Localization.Away p →+* RatFunc K :=
  IsLocalization.Away.lift p (isUnit_iff_ne_zero.mpr
    (show algebraMap (Polynomial K) (RatFunc K) p ≠ 0 by
      simpa only [map_zero] using (IsFractionRing.injective (Polynomial K) (RatFunc K)).ne hp))

theorem genericValue_apply (a : Polynomial K) :
    genericValue hp (algebraMap (Polynomial K) (Localization.Away p) a) =
      algebraMap (Polynomial K) (RatFunc K) a :=
  IsLocalization.Away.lift_eq _ _ _

theorem genericValue_inj : Function.Injective (genericValue hp) := by
  unfold genericValue IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  rw [(IsFractionRing.injective (Polynomial K) (RatFunc K)).eq_iff,
    (IsLocalization.injective (Localization.Away p)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hp)).eq_iff]

end
end RationalCurves.Extension
